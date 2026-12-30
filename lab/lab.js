(() => {
  "use strict";

  // Evaluate log |Γ(3/4 + it/2)| via the
  // real part of the Lanczos log-gamma formula with g = 7.
  const weights = [0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.3234287776531, -176.6150291621406, 12.507343278686905,
    -0.13857109526572012, 9.984369578019572e-6, 1.5056327351493116e-7];
  function logGamma(t) {
    const y = t / 2, u = 7.25;
    let re = weights[0], im = 0;
    for (let i = 1; i < weights.length; i++) {
      const x = i - .25, f = weights[i] / (x * x + y * y);
      re += f * x;
      im -= f * y;
    }
    return .5 * Math.log(2 * Math.PI) + .25 * Math.log(Math.hypot(u,y))
      - y * Math.atan2(y,u) - u + Math.log(Math.hypot(re,im));
  }

  // Equations (6.3)–(6.5), restricted to positive real μ.
  function signal(m, l) {
    const mu2 = l*l + m - 2.25;
    if (mu2 <= 0) return null;
    const mu = Math.sqrt(mu2), pi = Math.PI;
    const residue = Math.SQRT2 * Math.sinh(pi*l/2) / Math.sqrt(mu * Math.sinh(2*pi*mu));
    const rms = Math.exp(2*logGamma(mu) - logGamma(l+mu) - logGamma(l-mu));
    return {mu, residue, rms, amplitude: residue / rms};
  }
  function crossing(m, level) {
    let low = Math.sqrt(2.25 - m), high = Math.sqrt(2.25 - m + 1.3*1.3);
    for (let i = 0; i < 46; i++) {
      const l = (low + high) / 2;
      if (signal(m,l).amplitude > level) low = l;
      else high = l;
    }
    return (low + high) / 2;
  }
  const root = document.getElementById('figure-lab');
  if (!root) return;
  const $ = name => root.querySelector('#fl-' + name);
  const mass = $('mass'), mix = $('mixing'), chart = $('chart'), follow = $('follow');
  let m = -1.59, l = 2, unit, lower, upper, scale, width;
  const clip = (n,a,b) => Math.min(b,Math.max(a,n));
  const fixed = (n,k) => n.toFixed(k).replace('-','−');
  const text = (x,y,label,anchor='middle',cls='') =>
    '<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'" class="'+cls+'">'+label+'</text>';

  function drawSlice() {
    const a = Math.sqrt(2.25 - m);
    const min = Math.hypot(a,.13), max = Math.hypot(a,1.30);
    mix.min = min;
    mix.max = max;
    lower = crossing(m,3);
    unit = crossing(m,1);
    upper = crossing(m,.3);
    const span = max - a, left = a - .09*span, right = max + .02*span;
    width = Math.max(212,Math.floor(chart.getBoundingClientRect().width || 630));
    const height = Math.round(clip(width*.47,240,306));
    const x0 = 32, x1 = width - 16, y0 = 36, y1 = height - 48;
    const x = n => x0 + (x1-x0) * (n-left)/(right-left);
    const y = n => y0 + (y1-y0) * (1 - Math.log10(n))/2;
    const inverse = px => clip(left + (right-left)*(px-x0)/(x1-x0),min,max);
    scale = {x,y,inverse,y1};
    chart.setAttribute('viewBox','0 0 ' + width + ' ' + height);
    chart.style.height = height+'px';

    const parts = [text(x0,17,'Amplitude 𝒜<tspan baseline-shift="sub" font-size="10">σ</tspan> · log scale','start','fl-axis')];
    parts.push('<rect fill="#edf0f0" x="'+x0+'" y="'+y0+'" width="'+(x(a)-x0)+'" height="'+(y1-y0)+'"/>');
    parts.push('<rect fill="#e5f3ef" x="'+x(a)+'" y="'+y(3)+'" width="'+(x1-x(a))+'" height="'+(y(.3)-y(3))+'"/>');
    for (const v of [.1,.3,1,3,10]) {
      parts.push('<path stroke="'+(v===1?'#679e95':'#d5e2df')+'" d="M'+x0+' '+y(v)+'H'+x1+'" '+(v===1?'stroke-dasharray="5 4"':'')+'/>');
      parts.push(text(x0-8,y(v)+4,v,'end'));
    }
    parts.push('<path fill="none" stroke="#829698" d="M'+x(a)+' '+y0+'V'+y1+'M'+x0+' '+y1+'H'+x1+'"/>');
    const incr = [.05,.1,.2].find(v => x(a+v)-x(a) >= 46) || .2;
    for (let v=Math.ceil(left/incr)*incr; v<right; v+=incr) {
      parts.push('<path d="M'+x(v)+' '+y1+'v5" stroke="#829698"/>');
      parts.push(text(x(v),y1+19,v.toFixed(incr===.05 ? 2 : 1)));
    }
    parts.push(text((x0+x1)/2,height-4,'Mixing ρ/H','middle','fl-axis'));

    const start = crossing(m,10);
    let d='';
    for(let i=0;i<=300;i++){
      const ll = start + (max-start)*(i/300)**2;
      d += (i?'L':'M') + x(ll).toFixed(2)+' '+y(signal(m,ll).amplitude).toFixed(2);
    }
    parts.push('<path d="'+d+'" fill="none" stroke="#006e68" stroke-width="2.7" stroke-linecap="round"/>');
    for (const [ll,v] of [[lower,3],[unit,1],[upper,.3]]) {
      parts.push('<circle cx="'+x(ll)+'" cy="'+y(v)+'" r="'+(v===1?5:2.6)+'" fill="white" stroke="#006e68" stroke-width="1.8"/>');
    }
    parts.push('<g id="fl-marker"></g>');
    chart.innerHTML = parts.join('');
    $('range').textContent = 'The curve lies in the shaded band for ' + fixed(lower,3) + ' ≤ ρ/H ≤ ' + fixed(upper,3)
      + '. Unit amplitude occurs at ρ/H ≈ ' + fixed(unit,4) + '.';
  }

  function update() {
    if (follow.checked) l = unit;
    const p = signal(m,l);
    mix.value = l;
    mass.value = m;
    $('mass-val').textContent = fixed(m,2);
    $('mix-val').textContent = fixed(l,4);
    mix.setAttribute('aria-valuetext',fixed(l,4));
    $('frequency').textContent=fixed(p.mu,4);
    $('residue').textContent=fixed(p.residue,3);
    $('clock').textContent=fixed(p.rms,3);
    $('amplitude').textContent=fixed(p.amplitude,3);
    $('first').setAttribute('aria-pressed',m===-1.59 && Math.abs(l-2)<1e-7);
    $('next').setAttribute('aria-pressed',m===-1.59 && Math.abs(l-2.2)<1e-7);
    $('guide').textContent = follow.checked
      ? 'Vary the mass to follow the unit crossing. Set the bare mass to zero to recover μ* ≈ 0.54871. Changing the mixing releases the lock.'
      : 'Drag the point or change the mixing. Moving the mass slider holds μ fixed. The grey strip lies outside the oscillatory regime.';
    const {x,y,y1} = scale;
    const px=x(l), py=y(p.amplitude);
    $('marker').innerHTML = '<path stroke="#b64b27" stroke-width="1.4" stroke-dasharray="3 3" d="M'+px+' '+py+'V'+y1+'"/>' +
      '<circle fill="#b64b27" fill-opacity=".14" cx="'+px+'" cy="'+py+'" r="12"/>' +
      '<circle fill="#b64b27" stroke="#fff" stroke-width="2" cx="'+px+'" cy="'+py+'" r="6.2"/>';
  }

  function example(value) {
    follow.checked = false; m = -1.59; l = value;
    drawSlice(); update();
  }
  mass.addEventListener('input', () => {
    const mu = signal(m,l).mu;
    m = +mass.value;
    l = Math.sqrt(mu*mu + 2.25 - m);
    drawSlice(); update();
  });
  mix.addEventListener('input', () => {
    follow.checked = false;
    l = +mix.value; update();
  });
  follow.addEventListener('change',update);
  $('reset').addEventListener('click',()=>example(2));
  $('first').addEventListener('click',()=>example(2));
  $('next').addEventListener('click',()=>example(2.2));
  function select(event) {
    const box = chart.getBoundingClientRect();
    l = scale.inverse((event.clientX-box.left) * width/box.width);
    follow.checked=false;
    update();
  }
  chart.addEventListener('pointerdown',e=>{
    if (!e.isPrimary || e.button!==0) return;
    chart.setPointerCapture(e.pointerId);
    select(e);
  });
  chart.addEventListener('pointermove',e=>{
    if (chart.hasPointerCapture(e.pointerId)) select(e);
  });
  root.hidden = false;
  example(2);
  const resize=()=>{if (Math.floor(chart.getBoundingClientRect().width)!==width) {drawSlice(); update();}};
  if (typeof ResizeObserver !== 'undefined') new ResizeObserver(() => requestAnimationFrame(resize)).observe(root);
  else window.addEventListener('resize',resize);
})();
