(()=>{
 const $=s=>document.querySelector(s), results=$('#results'), code=$('#code'), lines=$('#lines'), search=$('#search');
 const equations={'AppA.simple_bound':'4.19','AppA.sum_from_modes':'4.20','Check.positive_saturation':'4.20','Highest.physical':'6.10','AppE.E1':'E.1'};
 const math={'AppA.simple_bound':'Sharp overlap bound','AppA.sum_from_modes':'Signed sum rule','Check.positive_saturation':'Positive-norm saturation','Highest.physical':'Highest-frequency bound','AppE.E1':'Unit-amplitude threshold'};
 let tab='theorems', key='', file='',current='', line=1;
 const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
 function color(t){
  return esc(t).replace(/--.*$|\/-.*$|^\s*.*-\/\s*$|\b(?:theorem|lemma|noncomputable|section|by|variable|namespace|import|private|structure|def|instance|where|end|open|have|let|intro|exact|apply|fun|if|then|else|match|with|obtain|example|constructor|cases|induction)\b|:=|[→∀∃∧∨ℂℝ]/g,s=>s.includes('--')||s.includes('/-')||s.includes('-/')?'<em>'+s+'</em>':/^[a-z]/.test(s)?'<b>'+s+'</b>':'<i>'+s+'</i>');
 }
 function list(reveal=false){
  const q=search.value.toLowerCase().trim(), groups=new Set();results.replaceChildren();
  for(const k of Object.keys(LEAN[tab])){
   const isThm=tab==='theorems', [part,mod]=isThm?LEAN.theorems[k]:['',k];
   if(q&&![k,mod,math[k]||'',equations[k]||''].join(' ').toLowerCase().includes(q))continue;
   if(part&&!groups.has(part)){
    const h=document.createElement('h4');h.textContent='Appendix '+part;results.append(h);groups.add(part);
   }
   const a=document.createElement('a');a.href='#'+k;a.textContent=k;
   if(equations[k]){const sm=document.createElement('small');sm.textContent='('+equations[k]+') '+math[k];a.prepend(sm)}
   if(k===(isThm?key:file))a.setAttribute('aria-current','true');results.append(a);
  }
  if(!results.childNodes.length)results.textContent='No matching entries.';
  const item=$('#results [aria-current]');
  if(reveal&&item)results.scrollTop+=item.getBoundingClientRect().top-results.getBoundingClientRect().top-65;
 }
 function choose(which){
  tab=which;
  for(const name of ['files','theorems'])$('#'+name).setAttribute('aria-pressed',name===tab);
 }
 function render(){
  const hash=location.hash.slice(1), [mod,num]=hash.split(':');
  const isFile=Object.hasOwn(LEAN.files,mod);
  key=Object.hasOwn(LEAN.theorems,hash)?hash:isFile?'':'AppA.simple_bound';
  const [section,f,n,type]=key?LEAN.theorems[key]:['',mod,Number(num)||1,''];
  file=f;line=Math.min(Math.max(Math.floor(n),1),LEAN.files[f].trimEnd().split('\n').length);
  choose(key?'theorems':'files');list(true);
  $('#name').textContent=key||file;$('#type').textContent=type;
  $('#declaration').hidden=!key;$('#declaration').open=false;
  $('#meta').textContent=(key?'Appendix '+section+'  ·  ':'')+'Lean 4.36.0  /  Mathlib v4.36.0';
  $('#location').textContent=(key?'Nilpotent.'+key+'   ·   ':'')+'Line '+line;
  const eq=equations[key],href=eq?'#eq-'+eq.replace('.','-'):section?'#section-'+section:'';
  $('#read').href='../index.html'+href;
  if(eq){
   const a=document.createElement('a');a.href=$('#read').href;a.textContent='Eq. ('+eq+') · '+math[key]+' ↗';
   $('#location').replaceChildren(a);
  }
  $('#filename').textContent=file;$('#raw').href='../anc/Nilpotent/'+file;
  if(current!==file){
   lines.innerHTML=LEAN.files[file].split('\n').map((s,i)=>'<div class="line"><a href="#'+file+':'+(i+1)+'">'+(i+1)+'</a>'+color(s)+'</div>').join('');
   current=file;
  }
  $('.here')?.classList.remove('here');const focus=lines.children[line-1];focus.classList.add('here');
  code.scrollLeft=0;code.scrollTop+=focus.getBoundingClientRect().top-code.getBoundingClientRect().top-72;
  document.title=(key||file)+' · Lean proofs';
  if(matchMedia('(max-width:850px)').matches&&hash) $('.work').scrollIntoView();
 }
 for(const name of ['files','theorems'])$('#'+name).onclick=()=>{choose(name);search.value='';list(true)};
 search.oninput=()=>{list();results.scrollTop=0};
 search.onkeydown=e=>{if(e.key==='Enter')$('#results a')?.click()};
 window.addEventListener('hashchange',render);render();
})();
