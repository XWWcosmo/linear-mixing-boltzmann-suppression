(()=>{
'use strict';
const $=s=>document.querySelector(s), all=s=>Array.from(document.querySelectorAll(s));
const catalog=$('#catalog'), finder=$('#filter'), ref=$('#reference'), picture=$('#picture');
// A fresh URL starts the one-shot GIF at frame one on each visit.
function observeComic(figure){
 const image=figure.querySelector('.zoom img'), still=image.src;
 const source=figure.dataset.animation;
 let gif, current, visit=0;
 function start(){
  if(!source.startsWith('data:'))return source+'?visit='+(++visit);
  if(!gif){
   const bytes=atob(source.slice(source.indexOf(',')+1));
   gif=new Blob([Uint8Array.from(bytes,c=>c.charCodeAt(0))],{type:'image/gif'});
  }
  return URL.createObjectURL(gif);
 }
 const bar=$('.bar');
 let observer;
 function watch(){
  observer?.disconnect();
  observer=new IntersectionObserver(entries=>{
   for(const entry of entries){
    if(!entry.isIntersecting){
     if(!current)continue;
     image.src=still;
     if(gif)URL.revokeObjectURL(current);
     current=null;
    }else if(!current && entry.intersectionRatio>=0.5){
     current=start();
     image.src=current;
    }
   }
  },{rootMargin:'-'+bar.offsetHeight+'px 0px 0px',threshold:[0,0.5]});
  observer.observe(image);
 }
 watch();
 new ResizeObserver(watch).observe(bar);
}
observeComic($('#fig-2'));
function addJump(el,name,label){
 const a=document.createElement('a'), span=document.createElement('span');
 a.href='#'+el.id; a.className='entry';span.textContent=name;a.append(span,document.createTextNode(label));$('#extra').append(a);
}
all('article figure[id^="fig-"]').forEach(el=>addJump(el,'Fig. '+el.id.slice(4),el.querySelector('img').alt));
all('.number').forEach(el=>{
 const box=el.closest('.display'), closest=Array.from(box.closest('.chapter').querySelectorAll('h2,h3')).filter(h=>h.compareDocumentPosition(box)&4).pop();
 addJump(box,el.textContent,'Equation '+el.textContent.slice(1,-1)+' · '+closest.textContent.trim());
});
// Build once, on demand. Each result links to an address in the static paper.
const outline=$('#outline'), matches=$('#matches'), status=$('#search-status');
const hint=status.textContent;
let index, shown=[];
function tokens(text){
 return Array.from(text.matchAll(/[\p{L}\p{N}\p{M}]+(?:\.\d+[a-z]?)*/gu),m=>({
  key:m[0].normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase(),
  start:m.index,end:m.index+m[0].length
 }));
}
function passage(element){
 // KaTeX contains visual HTML, MathML and source TeX. Read each formula once.
 let text='';
 const runs=[];
 function walk(node){
  const start=text.length;
  if(node.nodeType===3){
   text+=node.data;
   runs.push({start,end:text.length,node});
  }else if(node.nodeType===1){
   if(node.matches('.fn,.backlink,.proof-link,.number,.byline sup'))return;
   if(node.matches('.katex')){
    const math=node.querySelector('semantics')?.firstElementChild;
    if(math){
     text+=math.textContent;
     runs.push({start,end:text.length,math});
    }
    return;
   }
   if(node.matches('td,p,.display'))text+=' ';
   node.childNodes.forEach(walk);
  }
 }
 walk(element);
 return {text,runs};
}
function buildIndex(){
 const rows=[];
 function add(id,label,source,priority=0,extra=''){
  const {text,runs}=typeof source==='string'?{text:source,runs:[]}:passage(source);
  rows.push({id,label,text,runs,priority,words:tokens(text),extra});
 }
 add('top','Title',$('.cover h1'));
 add('top','Authors',$('.authors'));
 add('top','Affiliations',$('.affils'));
 let section='';
 for(const el of all('article h2,article h3,article section>p,article tbody tr,article figcaption,article li')){
  if(el.matches('h2,h3')){
   section=el.textContent.trim();
   const id=el.id||el.parentElement.id;
   add(id,id.startsWith('section-')?'Section':'Contents',el,4);
  }else if(el.matches('li')){
   const note=el.id.startsWith('note-');
   add(el.id,(note?'Footnote ':'Reference ')+el.id.split('-')[1],el,note?0:-1);
  }else if(el.matches('tr')){
   add(el.id,'Table 1 · Notation',el);
  }else if(el.matches('figcaption')){
   add(el.id,section,el,1,el.parentElement.querySelector('img')?.alt||'');
  }else add(el.id,section,el);
 }
 // Keep the existing shortcuts, without repeating a section title for every equation.
 for(const a of all('#extra a')){
  if(a.hash.startsWith('#eq-'))add(a.hash.slice(1),a.lastChild.textContent.split(' · ')[1],'Equation '+a.firstChild.textContent,5);
 }
 add('figure-lab','Interactive figure','Interactive Figure 5b · The single-branch amplitude',3);
 return rows;
}
function findRows(query){
 const terms=tokens(query).map(w=>w.key);
 if(!terms.length)return [];
 const quoted=/^["“].*["”]$/.test(query);
 const hit=(key,term)=>key===term||(!quoted&&term.length>2&&!/\d/.test(term)&&key.startsWith(term));
 const results=[];
 for(const row of index){
  let source=row;
  const hasAll=words=>terms.every(t=>words.some(w=>hit(w.key,t)));
  if(!hasAll(row.words)){
   if(!row.extra)continue;
   source={...row,text:row.extra,runs:[],words:tokens(row.extra),id:document.getElementById(row.id).parentElement.id};
   if(!hasAll(source.words))continue;
  }
  const {words}=source;
  const first=words.findIndex((w,i)=>terms.every((t,j)=>words[i+j]?.key===t));
  if(quoted&&first<0)continue;
  const hits=quoted?words.slice(first,first+terms.length):words.filter(w=>terms.some(t=>hit(w.key,t)));
  const score=(first<0?0:10)+row.priority;
  results.push({source,hits,focus:first<0?hits[0]:words[first],score});
 }
 results.sort((a,b)=>b.score-a.score);
 // "4.19", "Eq. (4.19)", "Fig. 2" and similar lookups open the numbered item.
 const direct=query.match(/^(?:(eq(?:uation)?|fig(?:ure)?|sec(?:tion)?|appendix|ref(?:erence)?|(?:foot)?note)\.?\s*)?\(?([a-e]|\d+)(?:\.(\d+[a-z]?))?\)?$/i);
 if(direct&&!quoted){
  const prefix=(direct[1]||'').toLowerCase(), number=direct[2].toUpperCase()+(direct[3]?'-'+direct[3].toLowerCase():'');
  const type=prefix.startsWith('eq')?'eq':prefix.startsWith('fig')?'fig':prefix.startsWith('ref')?'ref':prefix.endsWith('note')?'note':'section';
  const id=(!prefix&&direct[3]&&!document.getElementById('section-'+number)?'eq':type)+'-'+number;
  const target=document.getElementById(id);
  if(target&&(prefix||/^\d/.test(number)||direct[3])){
   const exact=index.find(row=>row.id===id);
   const caption=target.querySelector('figcaption');
   const source=exact||(caption?{id,label:'Figure '+number,...passage(caption)}:
    {id,label:'Equation group',text:'Equation ('+number.replace('-','.')+')',runs:[]});
   const rest=results.filter(r=>r.source.id!==id&&r.source.id!==caption?.id);
   return [{source,hits:[]},...rest];
  }
 }
 return results;
}
function snippet(link,{source,hits,focus}){
 const {text,runs}=source;
 let left=Math.max(0,(focus?.start||0)-64);
 if(left>0)left=text.lastIndexOf(' ',left)+1;
 // Keep separated keywords in view even when they are not a phrase.
 const end=text.indexOf(' ',Math.max(left+205,hits.at(-1)?.end||0));
 const right=end<0?text.length:end;
 if(left)link.append('…');
 // Insert only text and the inline MathML from the original article.
 const pieces=[...hits,...runs.filter(r=>r.math)].sort((a,b)=>a.start-b.start||Number(!!b.math)-Number(!!a.math));
 let pos=left;
 for(const part of pieces){
  if(part.start<pos||part.start>=right)continue;
  link.append(text.slice(pos,part.start));
  if(part.math){
   const math=document.createElementNS('http://www.w3.org/1998/Math/MathML','math');
   math.append(part.math.cloneNode(true));
   if(hits.some(w=>w.start>=part.start&&w.end<=part.end)){
    const mark=document.createElement('mark');mark.append(math);link.append(mark);
   }else link.append(math);
  }else{
   const mark=document.createElement('mark');mark.textContent=text.slice(part.start,part.end);link.append(mark);
  }
  pos=part.end;
 }
 link.append(text.slice(pos,right));
 if(right<text.length)link.append('…');
}
function emphasize({source,hits}){
 if(!window.CSS?.highlights)return;
 const selected=new Highlight();
 for(const hit of hits){
  const run=source.runs.find(r=>r.node&&r.start<=hit.start&&r.end>=hit.end);
  if(!run)continue;
  const range=new Range();
  range.setStart(run.node,hit.start-run.start);range.setEnd(run.node,hit.end-run.start);
  selected.add(range);
 }
 CSS.highlights.set('paper-match',selected);
}
function search(){
 const query=finder.value.trim();
 outline.hidden=!!query;matches.hidden=!query;
 matches.replaceChildren();
 matches.scrollTop=outline.scrollTop=0;
 window.CSS?.highlights?.delete('paper-match');
 if(!query){status.textContent=hint;shown=all('#outline .entry');return}
 index??=buildIndex();
 const rows=findRows(query);
 status.textContent=rows.length?rows.length+(rows.length===1?' result':' results'):'No matches. Try fewer words or check the spelling.';
 const list=document.createDocumentFragment();
 shown=rows.map(row=>{
  const link=document.createElement('a'),label=document.createElement('span');
  link.className='match';link.href='#'+row.source.id;
  label.textContent=row.source.label;link.append(label);
  snippet(link,row);
  link.onclick=()=>emphasize(row);
  list.append(link);return link;
 });
 matches.append(list);
}
function openSearch(){
 catalog.showModal();
 if(!finder.value)search();
 finder.focus();finder.select();
}
$('#contents').onclick=openSearch;
document.addEventListener('keydown',e=>{
 if(e.key==='/'&&!e.ctrlKey&&!e.altKey&&!e.metaKey&&!$('dialog[open]')&&!e.target.closest('input,textarea,select,[contenteditable]')){
  e.preventDefault();openSearch();
 }
});
finder.oninput=search;
catalog.addEventListener('keydown',e=>{
 if(e.isComposing)return;
 if(e.target===finder&&e.key==='Enter'){e.preventDefault();shown[0]?.click();return}
 if(e.key!=='ArrowDown'&&e.key!=='ArrowUp')return;
 const at=shown.indexOf(e.target);
 if(at<0&&e.target!==finder)return;
 e.preventDefault();
 if(e.key==='ArrowUp'&&at<=0)finder.focus();
 else shown[at+(e.key==='ArrowDown'?1:-1)]?.focus();
});
all('dialog').forEach(d=>{
 d.querySelector('.close').onclick=()=>d.close();
 d.onclick=e=>{if(e.target.closest('a'))d.close();else if(e.target===d){const b=d.getBoundingClientRect();if(e.clientX<b.left||e.clientX>b.right||e.clientY<b.top||e.clientY>b.bottom)d.close()}};
});
document.querySelector('article').addEventListener('click',e=>{
 if(e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
 const a=e.target.closest('a');if(!a)return;
 if(a.matches('.zoom')){
  e.preventDefault();const img=picture.querySelector('img');img.src=a.firstChild.src;img.alt=a.firstChild.alt;
  picture.querySelector('strong').textContent='Figure '+a.parentNode.id.slice(4);
  picture.querySelector('.legend').innerHTML=a.nextElementSibling.innerHTML;
  picture.showModal();return;
 }
 if(!a.matches('.cite a,.fn a,.xref'))return;
 const target=document.getElementById(a.hash.slice(1));if(!target)return;
 let title,desc;
 if(target.id.startsWith('ref-'))title='Reference '+target.id.slice(4);
 else if(target.id.startsWith('note-'))title='Footnote '+target.id.slice(5);
 else if(target.classList.contains('display'))title='Equation '+a.textContent;
 else return;
 e.preventDefault();$('#reference .dialog-head strong').textContent=title;
 $('#excerpt').innerHTML=target.innerHTML;
 $('#excerpt .number')?.remove();$('#excerpt .backlink')?.remove();
 $('#jump').href=a.hash;$('#jump').textContent='Go to '+title.toLowerCase()+' ↓';
 ref.showModal();
});
const nav=$('#toc'), links=all('#toc a'), marks=links.map(a=>[a,document.getElementById(a.hash.slice(1))]), progress=$('#progress');
let pending=false,was;
function update(){
 pending=false;
 const height=document.documentElement.scrollHeight-innerHeight;
 progress.style.transform='scaleX('+Math.min(1,scrollY/height)+')';
 if(!nav.offsetWidth)return;
 let active=marks[0][0];for(const [a,s] of marks){if(s.getBoundingClientRect().top>145)break;active=a}
 if(active===was)return;was=active;
 links.forEach(a=>a.classList.remove('current','active'));
 if(active.parentElement.classList.contains('subtoc')){active.classList.add('active');active.parentElement.previousElementSibling.classList.add('current')}
 else active.classList.add('current');
 const t=active.getBoundingClientRect(), h=nav.getBoundingClientRect();
 if(t.top<h.top||t.bottom>h.bottom)nav.scrollTop+=t.top-h.top-h.height/3;
}
function request(){if(!pending){pending=true;requestAnimationFrame(update)}}
window.addEventListener('scroll',request,{passive:true});window.addEventListener('resize',request);
window.addEventListener('load',request);request();
})();

// Reuse the paper's own typeset equations, illustrations and bibliography.
(()=>{
 const tip=document.createElement('div');
 tip.id='citation-tip';tip.setAttribute('role','tooltip');tip.hidden=true;
 document.body.append(tip);
 let active,timer;
 function hide(){
  clearTimeout(timer);
  active?.removeAttribute('aria-describedby');
  active=null;tip.hidden=true;
 }
 function bibliography(ref){
  tip.dataset.kind='citation';
  const title=document.createElement('strong'), authors=document.createElement('div');
  const em=ref.querySelector('em');
  // Most titles are italicised. One entry uses quotation marks.
  const [names,quoted]=ref.firstChild.textContent.split(', “');
  if(!em&&!quoted)return;
  title.replaceChildren(em?em.cloneNode(true):quoted.replace(/”\s*$/,''));
  authors.textContent=names.replace(/,\s*$/,'');
  tip.append(title,authors);
 }
 function label(text){
  const heading=document.createElement('div');
  heading.className='tip-label';heading.textContent=text;tip.append(heading);
 }
 function equations(link){
  tip.dataset.kind='equation';
  for(const id of (link.dataset.equations||link.hash.slice(1)).split(' ')){
   const box=document.getElementById(id);
   const math=box?.querySelector('.math-scroll'),number=box?.querySelector('.number');
   if(!math||!number)continue;
   label('Equation '+number.textContent);
   tip.append(math.cloneNode(true));
  }
 }
 function figure(ref,room){
  tip.dataset.kind='figure';
  const img=ref.querySelector('.zoom img').cloneNode(false);
  img.loading='eager';
  const ratio=Number(img.getAttribute('width'))/Number(img.getAttribute('height'));
  const height=Math.max(166,Math.min(420,room-60));
  img.style.width=Math.min(610,Math.round(height*ratio))+'px';
  label('Figure '+ref.id.slice(4));
  tip.append(img);
 }
 function show(link){
  if(document.querySelector('dialog[open]'))return;
  const ref=document.getElementById(link.hash.slice(1));
  if(!ref)return;
  const r=link.getBoundingClientRect(), edge=12, gap=8;
  const bar=document.querySelector('.bar').getBoundingClientRect().bottom;
  if(r.bottom<=bar||r.top>=document.documentElement.clientHeight)return;
  const above=r.top-bar-edge-gap;
  const below=document.documentElement.clientHeight-r.bottom-edge-gap;
  const room=Math.max(above,below);
  tip.replaceChildren();
  if(ref.id.startsWith('eq-'))equations(link);
  else if(ref.id.startsWith('fig-'))figure(ref,room);
  else bibliography(ref);
  if(!tip.childElementCount)return;
  tip.style.maxHeight=room+'px';
  tip.style.left=tip.style.top='0px';
  tip.hidden=false;
  tip.scrollTop=0;
  // Let KaTeX break at operators when a single line would be too small.
  for(const math of tip.querySelectorAll('.math-scroll')){
   const formula=math.querySelector('.katex-display');
   if(formula.scrollWidth>math.clientWidth){
    const fit=parseFloat(getComputedStyle(math).fontSize)*(math.clientWidth-2)/formula.scrollWidth;
    math.style.fontSize=Math.max(13,fit)+'px';
    if(fit<13){
     math.classList.add('wrap-equation');
     // An aligned block or a long fraction can stay indivisible.
     if(math.scrollWidth>math.clientWidth)
      math.style.fontSize=13*(math.clientWidth-6)/math.scrollWidth+'px';
    }
   }
  }
  const {width:w,height:h}=tip.getBoundingClientRect();
  const left=Math.min(r.left+(r.width-w)/2,document.documentElement.clientWidth-w-edge);
  tip.style.left=Math.max(edge,left)+'px';
  tip.style.top=(above>=h||above>=below?r.top-gap-h:r.bottom+gap)+'px';
  active=link;link.setAttribute('aria-describedby',tip.id);
 }
 function schedule(link,delay){
  clearTimeout(timer);
  if(active===link)return;
  hide();timer=setTimeout(()=>show(link),delay);
 }
 function leave(){clearTimeout(timer);timer=setTimeout(hide,160)}
 const targets='article .cite a[href^="#ref-"],article a[href^="#eq-"]:not(.number),article a[href^="#fig-"]';
 for(const link of document.querySelectorAll(targets)){
  link.addEventListener('pointerenter',e=>{if(e.pointerType!=='touch')schedule(link,170)});
  link.addEventListener('pointerleave',leave);
  link.addEventListener('focus',()=>{if(link.matches(':focus-visible'))schedule(link,60)});
  link.addEventListener('blur',hide);
 }
 tip.addEventListener('pointerenter',()=>clearTimeout(timer));
 tip.addEventListener('pointerleave',leave);
 document.addEventListener('click',e=>{if(!tip.contains(e.target))hide()},true);
 document.addEventListener('keydown',e=>{if(e.key==='Escape')hide()});
 document.addEventListener('focusin',e=>{if(e.target.closest('dialog'))hide()});
 document.addEventListener('close',hide,true);
 window.addEventListener('scroll',()=>{if(active)hide()},{passive:true});
 window.addEventListener('resize',hide);
 window.addEventListener('blur',hide);
})();
