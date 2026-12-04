"use strict";const __modules={},__cache={};const __native=require;function __load(n){if(!__modules[n])return __native(n);if(__cache[n])return __cache[n].exports;let m={exports:{}};__cache[n]=m;__modules[n](m,m.exports,__load);return m.exports;}
__modules["./primitives.cjs"]=function(module,exports,require){
'use strict';
const {performance}=require('node:perf_hooks');const DIRS=['up','right','down','left'];class Expired extends Error{};
function bits(a){let b=Buffer.alloc(Math.ceil(a.length/8));for(let i=0;i<a.length;i++)if(a[i])b[i>>3]|=1<<(i&7);return BigInt('0x'+b.reverse().toString('hex')); }
function cells(b,n){let s=b.toString(2),out=[];for(let i=s.indexOf('1');i>=0;i=s.indexOf('1',i+1))out.push(s.length-1-i);return out.reverse();}
class Graph{constructor(s,deadline=null){let w=this.w=s.width,h=this.h=s.height,n=this.n=w*h;this.block=new Uint8Array(n);for(let o of s.obstacles)this.block[o.y*w+o.x]=1;let a=this.adj=new Int32Array(n*4);for(let i=0;i<n;i++){if(deadline!==null&&(i&255)===0&&performance.now()>=deadline)throw new Expired;a[i*4]=i>=w?i-w:-1;a[i*4+1]=i%w<w-1?i+1:-1;a[i*4+2]=i<n-w?i+w:-1;a[i*4+3]=i%w?i-1:-1;}this.full=(1n<<BigInt(n))-1n;this.left=0n;for(let y=0;y<h;y++)this.left|=1n<<BigInt(y*w);this.right=this.left<<BigInt(w-1);this.edge=this.left|this.right|((1n<<BigInt(w))-1n)|(((1n<<BigInt(w))-1n)<<BigInt(n-w));this.blockbits=bits(this.block);this.free=this.full^this.blockbits;this.horizL=this.full^this.left;this.horizR=this.full^this.right;this.shift=BigInt(w);}
spread(f){return ((f&this.horizL)>>1n)|((f&this.horizR)<<1n)|(f>>this.shift)|(f<<this.shift);}}
function normalize(s,g,seat){let owner=new Int8Array(g.n),i=0;for(let row of s.owner)for(let j=0;j<row.length;j++){let c=row.charCodeAt(j);owner[i++]=c>=48&&c<=57?c-48:-1;}let ps=s.players.map(p=>[p.y*g.w+p.x,DIRS.indexOf(p.lastDir),p.trail.map(([x,y])=>y*g.w+x),p.stun,p.freeze,p.wing,p.index]),p=ps[seat],own=new Uint8Array(g.n),trail=new Uint8Array(g.n);for(let i=0;i<g.n;i++)own[i]=owner[i]===p[6];for(let i of p[2])trail[i]=1;return [owner,ps,own,trail];}
function bfsNaive(g,start,b){let {w,h,n}=g,d=Array(n).fill(-1),q=[start];d[start]=0;for(let head=0;head<q.length;head++){let i=q[head],x=i%w,y=Math.floor(i/w);for(let [a,c] of [[x,y-1],[x+1,y],[x,y+1],[x-1,y]])if(a>=0&&c>=0&&a<w&&c<h){let j=c*w+a;if(d[j]<0&&!b[j]){d[j]=d[i]+1;q.push(j);}}}return d;}
function bfs(g,start,b){let n=g.n,a=g.adj,d=new Int32Array(n).fill(-1),q=new Int32Array(n),t=1;d[start]=0;q[0]=start;for(let head=0;head<t;head++){let i=q[head],v=d[i]+1;for(let k=0;k<4;k++){let j=a[i*4+k];if(j>=0&&d[j]<0&&!b[j]){d[j]=v;q[t++]=j;}}}return d;}
function waveLayers(g,start,allowed){let f=1n<<BigInt(start),seen=f,ls=[];while(f){ls.push(f);f=g.spread(f)&allowed&~seen;seen|=f;}return ls;}
function waveField(g,start,allowed){let d=new Int32Array(g.n).fill(-1),ls=waveLayers(g,start,allowed);for(let t=0;t<ls.length;t++){let s=ls[t].toString(2);for(let i=0;i<s.length;i++)if(s[s.length-1-i]==='1')d[i]=t;}return d;}
function floodQ(g,o,tr){let {w,h,n,adj:a}=g,seen=new Uint8Array(n),q=new Int32Array(n),t=0;function add(i){if(!seen[i]&&!o[i]&&!tr[i]){seen[i]=1;q[t++]=i;}}for(let x=0;x<w;x++){add(x);add(n-w+x);}for(let y=0;y<h;y++){add(y*w);add(y*w+w-1);}for(let head=0;head<t;head++){let i=q[head];for(let k=0;k<4;k++){let j=a[i*4+k];if(j>=0)add(j);}}let out=[];for(let i=0;i<n;i++)if(!seen[i]&&!o[i]&&!g.block[i])out.push(i);return out;}
function floodBits(g,ob,tb){let allowed=g.full&~(ob|tb),seen=g.edge&allowed,f=seen;while(f){f=g.spread(f)&allowed&~seen;seen|=f;}return cells(g.full&~(seen|ob|g.blockbits),g.n);}
function directed(g,start,heading,b,goal=null,forbid=-1,deadline=null){let n=g.n,a=g.adj,d=new Int32Array(n*4).fill(-1),parent=goal?new Int32Array(n*4).fill(-1):null,q=new Int32Array(n*4),dist=new Int32Array(n).fill(-1),t=0;dist[start]=0;if(goal&&goal[start])return [];for(let k=0;k<4;k++){let j=a[start*4+k];if(j>=0&&!b[j]&&k!==forbid&&(heading<0||k!==(heading+2)%4)){let v=j*4+k;d[v]=1;q[t++]=v;dist[j]=1;}}for(let head=0;head<t;head++){if(deadline!==null&&(head&63)===0&&performance.now()>=deadline)throw new Expired;let u=q[head],i=u>>2,k=u&3;if(goal&&goal[i]){let p=[];while(u>=0){p.push(u&3);u=parent[u];}return p.reverse();}let z=d[u]+1;for(let a0=0;a0<4;a0++){let j=a[i*4+a0];if(j<0||a0===(k+2)%4||b[j])continue;let v=j*4+a0;if(d[v]<0){d[v]=z;q[t++]=v;if(parent)parent[v]=u;if(dist[j]<0)dist[j]=z;}}}return goal?null:dist;}
function eta(d,stun,freeze,wing){let idle=Math.max(stun,freeze),w=Math.max(0,wing-idle);if(d<0)return -1;if(!d)return 0;let fast=Math.min(d,2*w);return idle+Math.ceil(fast/2)+d-fast;}
function etaFields(g,ps){return ps.map(p=>{let d=directed(g,p[0],p[1],g.block),out=new Array(d.length);for(let i=0;i<d.length;i++)out[i]=eta(d[i],p[3],p[4],p[5]);return out;});}
function topology(g,deadline=null){let {n,adj:a,block:b,w}=g,deg=new Uint8Array(n),hist=[0,0,0,0,0],q=new Int32Array(n),removed=new Uint8Array(n),t=0;for(let i=0;i<n;i++){if(deadline!==null&&(i&255)===0&&performance.now()>=deadline)throw new Expired;if(!b[i]){for(let k=0;k<4;k++){let j=a[i*4+k];if(j>=0&&!b[j])deg[i]++;}hist[deg[i]]++;if(deg[i]<2){removed[i]=1;q[t++]=i;}}}for(let head=0;head<t;head++)for(let k=0;k<4;k++){let j=a[q[head]*4+k];if(j>=0&&!b[j]&&!removed[j]&&--deg[j]<2){removed[j]=1;q[t++]=j;}}let disc=new Int32Array(n).fill(-1),low=new Int32Array(n),par=new Int32Array(n).fill(-1),child=new Uint8Array(n),art=new Uint8Array(n),stack=new Int32Array(n),next=new Uint8Array(n),clock=0,bridges=0,components=0;for(let root=0;root<n;root++)if(!b[root]&&disc[root]<0){components++;disc[root]=low[root]=clock++;let h=1,work=0;stack[0]=root;while(h){if(deadline!==null&&((++work)&255)===0&&performance.now()>=deadline)throw new Expired;let u=stack[h-1],k=next[u]++;if(k<4){let v=a[u*4+k];if(v<0||b[v]||v===par[u])continue;if(disc[v]<0){par[v]=u;child[u]++;disc[v]=low[v]=clock++;stack[h++]=v;}else low[u]=Math.min(low[u],disc[v]);}else{h--;let p=par[u];if(p<0)art[u]=child[u]>1;else{low[p]=Math.min(low[p],low[u]);if(low[u]>disc[p])bridges++;if(par[p]>=0&&low[u]>=disc[p])art[p]=1;}}}}let squares=0,arts=0;for(let i=0;i<n;i++){arts+=art[i];if(i<n-w&&i%w<w-1&&!b[i]&&!b[i+1]&&!b[i+w]&&!b[i+w+1])squares++;}return [...hist,clock-t,arts,bridges,components,squares];}
function routeBlock(g,tr,ps,seat){let b=g.block.slice();for(let i=0;i<b.length;i++)b[i]|=tr[i];ps.forEach((p,i)=>{if(i!==seat)b[p[0]]=1;});return b;}
function returns(g,ps,seat,o,tr){let p=ps[seat],b=routeBlock(g,tr,ps,seat),a=directed(g,p[0],p[1],b,o);return [a,a?.length?directed(g,p[0],p[1],b,o,a[0]):null];}
function fallback(g,ps,seat,o,tr,maxtrail=120){let p=ps[seat];if(Math.max(p[3],p[4]))return null;let occ=new Set(ps.filter((_,i)=>i!==seat).map(p=>p[0])),best=4,score=2;for(let k=0;k<4;k++){let j=g.adj[p[0]*4+k];if(j>=0&&!g.block[j]&&!tr[j]&&!occ.has(j)&&(p[1]<0||k!==(p[1]+2)%4)&&(o[j]||p[2].length<maxtrail)&&Number(!o[j])<score){best=k;score=Number(!o[j]);}}return best;}
function simulate(g,p,own,trail,steps,maxtrail,wingCheck=true){if(!steps.length||(wingCheck&&(steps.length>1+Number(p[5]>0)||Math.max(p[3],p[4]))))return null;let [i,k]=p,path=[];for(let a of steps){if(a<0||a>=4||(k>=0&&a===(k+2)%4))return null;i=g.adj[i*4+a];k=a;if(i<0||g.block[i])return null;path.push(i);}let tr=trail.slice(),o=own.slice(),gained=0,length=tr.reduce((a,b)=>a+b,0);for(let i of path){if(tr[i])return null;if(o[i]){if(length){let c=floodBits(g,bits(o),bits(tr));gained+=c.length;for(let j of c)o[j]=1;tr=new Uint8Array(g.n);length=0;}}else{tr[i]=1;if(++length>maxtrail)return null;}}return [i,k,gained,length];}
function itemRaces(g,s,ps,fields,seat,owner){let out=[],remaining=s.config.maxTurns-s.turn,r=s.rules,areas=s.players.map(p=>p.area),me=ps[seat],index=me[6],rows=new Int32Array(g.h);for(let i=0;i<g.n;i++)if(owner[i]!==index&&!g.block[i])rows[Math.floor(i/g.w)]++;let rowSum=rows.reduce((a,b)=>a+b,0),order=ps.map((p,j)=>j).filter(j=>j!==seat).sort((a,b)=>areas[b]-areas[a]||a-b);for(let item of [...s.items,...s.upcomingItems]){let typ=item.type,size=['saber','megabomb'].includes(typ)?2:1,fp=[];for(let dy=0;dy<size;dy++)for(let dx=0;dx<size;dx++)if(item.x+dx<g.w&&item.y+dy<g.h)fp.push((item.y+dy)*g.w+item.x+dx);let warn=Math.max(0,(item.turn??s.turn)-s.turn),ts=fields.map(f=>{let ds=fp.map(i=>f[i]).filter(d=>d>=0);return ds.length?Math.max(warn,Math.min(...ds)):-1;}),mine=ts[seat],es=ts.filter((t,j)=>j!==seat&&t>=0),enemy=es.length?Math.min(...es):-1,delay=r.saberDelayTurns===0?0:Math.max(r.saberDelayTurns,Math.ceil(2500/s.tickInterval)),horizon=mine>=0?Math.max(0,remaining-mine):0,value=0;if(typ==='saber')value=horizon>=delay?Math.floor(rowSum*Math.min(r.saberRows,g.h)/g.h):0;else if(typ==='hourglass')value=order.slice(0,r.freezeTargets).reduce((a,j)=>a+Math.max(0,Math.min(horizon,r.freezeTurns[1])-ps[j][4]),0);else if(typ==='wing')value=Math.max(0,Math.min(horizon,r.wingTurns[1])-Math.max(0,me[5]-Math.max(0,mine)));else if(typ==='bomb')value=horizon?Math.min(Math.max(0,...order.map(j=>areas[j])),r.bombSize[1]**2):0;else value=horizon?order.reduce((a,j)=>a+Math.min(areas[j],r.megaBombSize**2),0):0;out.push([mine,enemy,value]);}return out;}
function candidates(g,s,ps,seat,o,tr,deadline=null,limit=12){if(deadline!==null&&performance.now()>=deadline)throw new Expired;let p=ps[seat],b=routeBlock(g,tr,ps,seat),result=[],maxtrail=s.rules.maxTrail,attempt=0;for(let k=0;k<4;k++){if(p[1]>=0&&k===(p[1]+2)%4)continue;for(let length of [2,4,6]){if(attempt++>=limit)return result;if(deadline!==null&&performance.now()>=deadline)return result;let i=p[0],prefix=[],bb=b.slice(),outside=!o[i],ok=true;for(let z=0;z<length;z++){i=g.adj[i*4+k];if(i<0||bb[i]||(outside&&o[i])){ok=false;break;}prefix.push(k);if(!o[i]){outside=true;bb[i]=1;}}if(!ok||!outside)continue;let r;try{r=directed(g,i,k,bb,o,-1,deadline);}catch(e){if(e instanceof Expired)return result;throw e;}if(r===null)continue;if(deadline!==null&&performance.now()>=deadline)return result;let path=prefix.concat(r),sim=simulate(g,p,o,tr,path,maxtrail,false);if(sim===null)continue;let t=eta(path.length,p[3],p[4],p[5]);if(t<=s.config.maxTurns-s.turn)result.push([path,sim[2],t]);}}return result;}
module.exports={Graph,bits,cells,normalize,bfsNaive,bfs,waveLayers,waveField,floodQ,floodBits,directed,eta,etaFields,topology,returns,fallback,simulate,itemRaces,candidates,Expired};

function headingWave(g,start,heading,allowed){let sb=1n<<BigInt(start),f=Array.from({length:4},(_,k)=>heading<0||heading===k?sb:0n),seen=f.slice(),allseen=sb,d=new Int32Array(g.n).fill(-1),t=0;d[start]=0;while(f.some(x=>x!==0n)){let [u,r,b,l]=f;t++;f=[((u|r|l)>>g.shift)&allowed&~seen[0],(((u|r|b)&g.horizR)<<1n)&allowed&~seen[1],((r|b|l)<<g.shift)&allowed&~seen[2],(((u|b|l)&g.horizL)>>1n)&allowed&~seen[3]];let fresh=(f[0]|f[1]|f[2]|f[3])&~allseen;for(let i of cells(fresh,g.n))d[i]=t;allseen|=fresh;for(let k=0;k<4;k++)seen[k]|=f[k];}return d;}
class BFSScratch{constructor(g){this.d=new Int32Array(g.n);this.q=new Int32Array(g.n);}run(g,start,b){let d=this.d,q=this.q,a=g.adj,t=1;d.fill(-1);d[start]=0;q[0]=start;for(let h=0;h<t;h++){let i=q[h],v=d[i]+1;for(let k=0;k<4;k++){let j=a[i*4+k];if(j>=0&&d[j]<0&&!b[j]){d[j]=v;q[t++]=j;}}}return d;}}
module.exports.headingWave=headingWave;module.exports.BFSScratch=BFSScratch;

};
__modules["./effects.cjs"]=function(module,exports,require){
'use strict';const {performance}=require('node:perf_hooks'),{Expired}=require('./primitives.cjs');
function effects(g,s,owner,ps,seat,deadline=null){let p=ps[seat],index=p[6],{n,w,h}=g,r=s.rules,remaining=Math.max(0,s.config.maxTurns-s.turn),other=ps.map((_,i)=>i).filter(j=>j!==seat),occupied=new Set(ps.map(q=>q[0])),opp=new Set(occupied),trail=new Set(p[2]),areas=new Int32Array(ps.length),byrow=new Int32Array(h),enemyrow=new Int32Array(h),centers=ps.map(()=>[]);opp.delete(p[0]);let stride=w+1,prefix=new Int32Array((w+1)*(h+1));for(let y=0;y<h;y++){if(deadline!==null&&performance.now()>=deadline)throw new Expired;let rs=0;for(let x=0;x<w;x++){let i=y*w+x,v=owner[i];if(v>=0&&v<ps.length){areas[v]++;centers[v].push(i);}if(v!==index&&!g.block[i]&&!trail.has(i)&&!opp.has(i)){byrow[y]++;enemyrow[y]+=Number(v>=0);}rs+=Number(v>=0&&v!==index&&!occupied.has(i));let j=(y+1)*stride+x+1;prefix[j]=prefix[j-stride]+rs;}}
let height=Math.min(h,r.saberRows),starts=Array.from({length:h-height+1},(_,i)=>i),free=starts.filter(y=>!s.pendingSlashes.some(z=>y<=z.rows[1]&&y+height-1>=z.rows[0]));if(free.length)starts=free;let gain=0,enemy=0,cut=0,rows=other.map(j=>new Set(ps[j][2].map(i=>Math.floor(i/w))));for(let y of starts){for(let a=y;a<y+height;a++){gain+=byrow[a];enemy+=enemyrow[a];}for(let rs of rows)for(let a=y;a<y+height;a++)if(rs.has(a)){cut++;break;}}
let delay=r.saberDelayTurns===0?0:Math.max(r.saberDelayTurns,Math.ceil(2500/s.tickInterval)),turns=Math.max(0,remaining-1),[fmin,fmax]=r.freezeTurns,freeze=[];for(let j of other){let greater=other.filter(k=>areas[ps[k][6]]>areas[ps[j][6]]).length,equal=other.filter(k=>areas[ps[k][6]]===areas[ps[j][6]]).length,chosen=Math.max(0,Math.min(equal,r.freezeTargets-greater)),old=Math.max(0,ps[j][4]-1),stun=Math.max(0,ps[j][3]-1),inc=0;for(let t=fmin;t<=fmax;t++)inc+=Math.max(0,Math.min(turns,Math.max(old,stun,t))-Math.min(turns,Math.max(old,stun)));freeze.push([j,chosen,equal,inc,fmax-fmin+1]);}
let [wmin,wmax]=r.wingTurns,old=Math.max(0,p[5]-1),disabled=Math.max(0,Math.max(p[3],p[4])-1),wing=0;for(let t=wmin;t<=wmax;t++)wing+=Math.max(0,Math.min(turns,t)-Math.max(disabled,Math.min(turns,old)));
function blastSum(j,sizes){let cs=centers[ps[j][6]],total=0;for(let a of sizes){let d=Math.floor((a-1)/2);for(let [k,i] of cs.entries()){if(deadline!==null&&(k&255)===0&&performance.now()>=deadline)throw new Expired;let x=i%w,y=Math.floor(i/w),x0=Math.max(0,x-d),x1=Math.min(w,x-d+a),y0=Math.max(0,y-d),y1=Math.min(h,y-d+a);total+=prefix[y1*stride+x1]-prefix[y0*stride+x1]-prefix[y1*stride+x0]+prefix[y0*stride+x0];}}return [j,total,cs.length*sizes.length];}
let maxarea=Math.max(0,...other.map(j=>areas[ps[j][6]])),sizes=Array.from({length:r.bombSize[1]-r.bombSize[0]+1},(_,i)=>i+r.bombSize[0]),bomb=other.filter(j=>maxarea>0&&areas[ps[j][6]]===maxarea).map(j=>blastSum(j,sizes)),mega=other.filter(j=>areas[ps[j][6]]>0).map(j=>blastSum(j,[r.megaBombSize]));return {saber:[starts.length,gain,enemy,cut,delay,remaining>0&&delay<=turns],hourglass:freeze,wing:[wing,wmax-wmin+1],bomb_ties:bomb,mega_static:mega};}
module.exports={effects};

};
__modules["./core.cjs"]=function(module,exports,require){
'use strict';
const P=require('./primitives.cjs'),{effects}=require('./effects.cjs'),{performance}=require('node:perf_hooks');
const DIR=['up','right','down','left'],INF=1e6;
class Budget{constructor(ms,start=performance.now()){this.end=start+Math.max(0,Math.min(60,ms-15));this.work=0;} ok(){return this.work<180&&performance.now()<this.end;} check(){if(!this.ok())throw new P.Expired;} }
function rawFallback(s,p,mask=0){if(!p||p.stun||p.freeze)return null;const rev=(DIR.indexOf(p.lastDir)+2)%4,w=s.width,h=s.height,occ=new Set(s.players.filter(q=>q!==p).map(q=>q.y*w+q.x)),tr=new Set(p.trail.map(([x,y])=>y*w+x)),blocked=new Set(s.obstacles.map(o=>o.y*w+o.x)),valid=(x,y)=>x>=0&&y>=0&&x<w&&y<h&&!blocked.has(y*w+x);let best='stay',v=-Infinity;for(let k=0;k<4;k++){if((mask&(1<<k))||p.lastDir&&DIR.includes(p.lastDir)&&k===rev)continue;let x=p.x+[0,1,0,-1][k],y=p.y+[-1,0,1,0][k],i=y*w+x;if(!valid(x,y)||occ.has(i)||tr.has(i))continue;let home=s.owner[y][x]===String(p.index);if(!home&&p.trail.length>=s.rules.maxTrail)continue;let xx=x,yy=y,kk=k,trap=false;for(let d=0;d<Math.min(32,s.config.maxTurns-s.turn-1);d++){let opts=[];for(let j=0;j<4;j++)if(j!==(kk+2)%4&&valid(xx+[0,1,0,-1][j],yy+[-1,0,1,0][j]))opts.push(j);if(opts.length===0){trap=true;break;}if(opts.length!==1)break;kk=opts[0];xx+=[0,1,0,-1][kk];yy+=[-1,0,1,0][kk];}if(trap)continue;let score=(home?5:0)+(k===DIR.indexOf(p.lastDir)?0.2:0);if(score>v){best=DIR[k];v=score;}}return best;}
// Last-resort legal cancellation when no ordinary geometric action remains.
// Self-trail triggers own stun in the verified practice engine; never used as a normal move.
function trappedReset(s,p){if(!p||p.stun||p.freeze||!p.trail.length)return null;let w=s.width,h=s.height,rev=DIR.indexOf(p.lastDir),trail=new Set(p.trail.map(([x,y])=>y*w+x)),wall=new Set(s.obstacles.map(o=>o.y*w+o.x)),occ=new Set(s.players.filter(q=>q!==p).map(q=>q.y*w+q.x)),overflow=[],self=[],ordinary=[];
 for(let k=0;k<4;k++){if(rev>=0&&k===(rev+2)%4)continue;let x=p.x+[0,1,0,-1][k],y=p.y+[-1,0,1,0][k],i=y*w+x;if(x<0||y<0||x>=w||y>=h||wall.has(i)||occ.has(i))continue;if(trail.has(i))self.push(DIR[k]);else if(p.trail.length>=s.rules.maxTrail&&s.owner[y][x]!==String(p.index))overflow.push(DIR[k]);else ordinary.push(DIR[k]);}
 if(ordinary.length)return null;if(overflow.length)return overflow[0];if(s.config.maxTurns-s.turn>(s.rules.stunTurns??10)+1&&self.length)return self[0];return null;}
class Search{constructor(g){this.g=g;this.q=new Int32Array(g.n*4);this.d=new Int32Array(g.n*4);this.par=new Int32Array(g.n*4);this.dist=new Int32Array(g.n);this.end=new Int32Array(g.n);}
run(start,heading,block,budget,goal=null,max=INF,forbid=-1){let {g,q,d,par,dist,end}=this,t=0;d.fill(-1);dist.fill(-1);end.fill(-1);dist[start]=0;if(goal&&goal[start])return [];if(max<1)return goal?null:this;for(let k=0;k<4;k++){let j=g.adj[start*4+k];if(j<0||block[j]||k===forbid||(heading>=0&&k===(heading+2)%4))continue;let z=j*4+k;d[z]=1;par[z]=-1;q[t++]=z;if(dist[j]<0){dist[j]=1;end[j]=z;}}for(let h=0;h<t;h++){if((h&127)===0)budget.check();let z=q[h],i=z>>2,k=z&3;if(goal&&goal[i])return this.pathState(z);if(d[z]>=max)continue;for(let a=0;a<4;a++){let j=g.adj[i*4+a],v=j*4+a;if(j<0||block[j]||a===(k+2)%4||d[v]>=0)continue;d[v]=d[z]+1;par[v]=z;q[t++]=v;if(dist[j]<0){dist[j]=d[v];end[j]=v;}}}return goal?null:this;}
pathState(z){let a=[];while(z>=0){a.push(z&3);z=this.par[z];}return a.reverse();}path(i){return this.dist[i]===0?[]:this.end[i]<0?null:this.pathState(this.end[i]);}}
// Public-state collision exposure: uniform over feasible enemy headings, not a prediction of policy.
// Second substep covers a rival taking one step or spending Wing; optimistic independence is not a guarantee.
function collisionFields(c){let {g,ps,seat,owner}=c,f=new Float32Array(g.n),h=new Float32Array(g.n);for(let [j,q] of ps.entries()){if(j===seat||q[3]||q[4])continue;let opts=[];for(let k=0;k<4;k++){let x=g.adj[q[0]*4+k];if(x>=0&&!g.block[x]&&(q[1]<0||k!==(q[1]+2)%4))opts.push([x,k]);}for(let [x,k] of opts){let prob=1/opts.length;f[x]=1-(1-f[x])*(1-prob);let ys=[];if(q[5])for(let a=0;a<4;a++){let y=g.adj[x*4+a];if(y>=0&&!g.block[y]&&a!==(k+2)%4)ys.push(y);}h[x]=1-(1-h[x])*(1-prob*(ys.length?.5:1));for(let y of ys)h[y]=1-(1-h[y])*(1-prob*.5/ys.length);}}return [f,h];}
function collisionRisk(c,path){let i=c.p[0],r=0;for(let [j,k] of path.slice(0,c.p[5]?2:1).entries()){i=c.g.adj[i*4+k];if(i<0)return 1;r=1-(1-r)*(1-c.collision[j][i]);}return r;}
class Core{constructor(){this.key='';this.g=null;this.old=null;this.history=[];this.lastTurn=-1;this.info=null;}
prepare(s,seat,budget){let key=s.width+'x'+s.height+':'+s.obstacles.map(b=>b.x+','+b.y).sort().join(';');if(key!==this.key||s.turn<this.lastTurn){this.g=new P.Graph(s,budget.end);this.key=key;this.old=null;this.history=[];this.topo=null;this.search=new Search(this.g);this.route=new Search(this.g);this.degree=new Uint8Array(this.g.n);for(let i=0;i<this.g.n;i++)for(let k=0;k<4;k++){let j=this.g.adj[i*4+k];if(j>=0&&!this.g.block[j])this.degree[i]++;}let deg=this.degree.slice(),q=new Int32Array(this.g.n),tail=0;this.coreMask=new Uint8Array(this.g.n);for(let i=0;i<this.g.n;i++)if(!this.g.block[i]){this.coreMask[i]=1;if(deg[i]<2){this.coreMask[i]=0;q[tail++]=i;}}for(let head=0;head<tail;head++){let i=q[head];for(let k=0;k<4;k++){let j=this.g.adj[i*4+k];if(j>=0&&this.coreMask[j]&&--deg[j]<2){this.coreMask[j]=0;q[tail++]=j;}}}this.coreDepth=new Int32Array(this.g.n).fill(-1);tail=0;for(let i=0;i<this.g.n;i++)if(this.coreMask[i]){this.coreDepth[i]=0;q[tail++]=i;}for(let h=0;h<tail;h++){let i=q[h];for(let k=0;k<4;k++){let j=this.g.adj[i*4+k];if(j>=0&&!this.g.block[j]&&this.coreDepth[j]<0){this.coreDepth[j]=this.coreDepth[i]+1;q[tail++]=j;}}}}let g=this.g,[owner,ps,own,tr]=P.normalize(s,g,seat),p=ps[seat];if(s.turn!==this.lastTurn){this.history.push(p[0]);if(this.history.length>20)this.history.shift();this.lastTurn=s.turn;}let block=g.block.slice(),occ=new Uint8Array(g.n);for(let j=0;j<ps.length;j++)if(j!==seat){occ[ps[j][0]]=1;block[ps[j][0]]=1;}for(let j of p[2])block[j]=1;let c={s,g,owner,ps,p,seat,own,tr,block,occ,budget,remain:s.config.maxTurns-s.turn,me:s.players[seat],ob:P.bits(own),tb:P.bits(tr)};c.collision=collisionFields(c);return c;}
// Keep the raw legal fallback before heavy work, then refine it using the actual graph.
shieldFallback(c,a){if(a===null)return null;let k=DIR.indexOf(a);if(k>=0&&this.legal(c,[k])&&collisionRisk(c,[k])===0)return a;let best='stay',v=-Infinity;for(let k=0;k<4;k++){if(!this.legal(c,[k]))continue;let j=c.g.adj[c.p[0]*4+k],value=(c.own[j]?5:0)+this.degree[j]*.15+(k===c.p[1]?.2:0)-collisionRisk(c,[k])*(12+Math.min(20,c.p[2].length));if(value>v){best=DIR[k];v=value;}}return best;}

legal(c,steps){if(!steps?.length||steps.length>1+Number(c.p[5]>0)||(this.avoidMask&(1<<steps[0])))return false;let i=c.p[0],k=c.p[1],len=c.p[2].length,closed=false,seen=new Set;for(let a of steps){if(k>=0&&a===(k+2)%4)return false;i=c.g.adj[i*4+a];if(i<0||c.g.block[i]||c.occ[i]||(!closed&&c.tr[i])||seen.has(i))return false;if(c.own[i]){if(len)closed=true;len=0;}else if(++len>c.s.rules.maxTrail)return false;seen.add(i);k=a;}return c.remain<=1||(this.coreDepth[i]>=0?this.coreDepth[i]<=Math.max(0,this.coreDepth[c.p[0]]-steps.length):this.degree[i]>=2);}
// If even a static directed search (ignoring temporary opponents) cannot close
// within the trail/turn limits, choose the earliest deliberate reset route.
// This is not speculative combat: all selected steps obey heading and wall constraints.
recoverLostAnchor(c){let {g,p,own,tr,occ,budget,s,remain}=c;if(!p[2].length||!own.some(Boolean))return null;
 let limit=Math.min(s.rules.maxTrail-p[2].length+1,remain*2);if(limit<=0)return null;
 let staticBlock=g.block.slice();for(let i of p[2])staticBlock[i]=1;
 let possible=this.route.run(p[0],p[1],staticBlock,budget,own,limit);if(possible!==null)return null;
 // Find a reachable reset endpoint that also leaves a feasible route home.
 // Existing trail is blocked until the last step; distance after reset uses
 // the restored heading-free graph, with current occupancy as a snapshot.
 let actual=g.block.slice(),home=new Int32Array(g.n).fill(-1),q=new Int32Array(g.n),tail=0;
 for(let i=0;i<g.n;i++)if(occ[i])actual[i]=1;
 for(let i=0;i<g.n;i++)if(own[i]&&!actual[i]){home[i]=0;q[tail++]=i;}
 for(let h=0;h<tail;h++){if((h&127)===0)budget.check();let i=q[h];for(let k=0;k<4;k++){let j=g.adj[i*4+k];if(j>=0&&!actual[j]&&home[j]<0){home[j]=home[i]+1;q[tail++]=j;}}}
 let blocked=actual.slice();for(let i of p[2])blocked[i]=1;
 let tree=this.search.run(p[0],p[1],blocked,budget,null,Math.min(23,remain-1)),reset=null,best=Infinity;
 let stunTime=s.rules.stunTurns??10;
 function offer(prefix,i,k,a){let j=g.adj[i*4+a];if(j<0||actual[j]||!tr[j]||j===p[0]||own[j]||k>=0&&a===(k+2)%4)return;
  let d=home[j];if(d<0||d>s.rules.maxTrail+1)return;
  if(prefix.length>s.rules.maxTrail-p[2].length)return;let steps=prefix.concat(a),t=P.eta(steps.length,0,0,p[5]);if(t+stunTime+d>=remain)return;
  let seen=new Set(),z=p[0];for(let h of steps){z=g.adj[z*4+h];if(seen.has(z)||z===p[0])return;seen.add(z);}
  // A reset closer to a reachable anchor has real post-stun value.
  let cost=t+stunTime+d;if(cost<best){best=cost;reset=steps;}}
 for(let a=0;a<4;a++)offer([],p[0],p[1],a);
 for(let i=0;i<g.n;i++){if((i&255)===0)budget.check();for(let k=0;k<4;k++){let z=i*4+k;if(tree.d[z]<1||tree.d[z]>=24)continue;for(let a=0;a<4;a++){let j=g.adj[i*4+a];if(j<0||!tr[j]||j===p[0])continue;offer(tree.pathState(z),i,k,a);}}}
 // If no endpoint has a demonstrated route home, preserve the previous
 // recovery policy rather than make an unverified long detour.
 if(!reset){let goal=tr.slice();goal[p[0]]=0;reset=this.route.run(p[0],p[1],actual,budget,goal,Math.min(24,remain));}
 if(!reset?.length||reset.length-1>s.rules.maxTrail-p[2].length)return null;
 let resetPos=p[0],resetSeen=new Set([resetPos]);for(let [step,d] of reset.entries()){resetPos=g.adj[resetPos*4+d];if(resetPos<0||actual[resetPos]||resetSeen.has(resetPos)||own[resetPos]||(step<reset.length-1&&tr[resetPos]))return null;resetSeen.add(resetPos);}if(!tr[resetPos])return null;
 let stun=s.rules.stunTurns??10,eta=P.eta(reset.length,0,0,p[5]);if(eta+stun+1>=remain)return null;
 // When the natural length cancellation would be at least as fast, don't force stun.
 if(P.eta(s.rules.maxTrail-p[2].length+1,0,0,p[5])<=eta+stun)return null;
 let k=reset[0],j=g.adj[p[0]*4+k];if(j<0||actual[j]||p[1]>=0&&k===(p[1]+2)%4)return null;return DIR[k];}
returnPath(c,prefix=[],alternate=false){let {g,p,own,budget}=c,b=c.block.slice(),i=p[0],k=p[1],outside=!own[i]||p[2].length>0,len=p[2].length,seen=new Set([i]);
 let available=c.remain+Math.min(c.remain,p[5]);
 for(let [step,a] of prefix.entries()){if(step>=available||k>=0&&a===(k+2)%4)return null;i=g.adj[i*4+a];if(i<0||b[i]||(seen.has(i)&&!(i===p[0]&&own[i]&&outside)))return null;seen.add(i);k=a;if(own[i]&&outside)return prefix.slice(0,step+1);if(!own[i]){outside=true;b[i]=1;if(++len>c.s.rules.maxTrail)return null;}}
 if(!outside)return prefix;
 // Closing step is not a new trail cell. Subtract the actual outbound prefix.
 let max=Math.min(c.s.rules.maxTrail-len+1,available-prefix.length);if(max<1)return null;
 const valid=r=>{if(!r?.length||r.length>max)return false;let z=i,used=new Set(seen);for(let [j,a] of r.entries()){z=g.adj[z*4+a];if(z<0||b[z]||(used.has(z)&&!(z===p[0]&&own[z]&&j===r.length-1)))return false;used.add(z);}return !!own[z];};
 let ret=this.route.run(i,k,b,budget,own,max,-1);if(!valid(ret))return null;
 if(alternate&&ret.length){let alt=b.slice(),z=i;for(let a of ret){z=g.adj[z*4+a];if(!own[z])alt[z]=1;}let r=this.route.run(i,k,alt,budget,own,max,ret[0]);if(valid(r))return prefix.concat(r);}return prefix.concat(ret);}
// Recovery: prefer alternate home routes that avoid near-term enemy reach. All routes still obey heading/trail.
repairRoutes(c,base){let {g,p,own,block,budget}=c,out=[];if(!base?.length)return out;for(let margin of [1,3]){if(!budget.ok())break;let b=block.slice();for(let i=0;i<g.n;i++)if(c.enemy[i]<=margin&&!own[i])b[i]=1;let r=this.route.run(p[0],p[1],b,budget,own,Math.min(c.s.rules.maxTrail-p[2].length+1,base.length+8,c.remain+Math.min(c.remain,p[5])));if(r?.length)out.push(r);}for(let k=0;k<4;k++){if(!budget.ok())break;if(k===base[0]||p[1]>=0&&k===(p[1]+2)%4)continue;let path=this.returnPath(c,[k]);if(path?.length&&path.length<=base.length+8)out.push(path);}return out;}

threat(c){let {g,ps,p,seat,s,budget}=c;let fields=[],enemy=new Float64Array(g.n).fill(INF),cutAt=new Int16Array(g.n).fill(-1),close=[];for(let j=0;j<ps.length;j++){budget.check();let q=ps[j];let ds=this.route.run(q[0],q[1],g.block,budget).dist;let f=new Float64Array(g.n);for(let i=0;i<g.n;i++){let t=P.eta(ds[i],q[3],q[4],q[5]);f[i]=t<0?INF:t;if(j!==seat&&f[i]<enemy[i])enemy[i]=f[i];}fields.push(f);if(j!==seat){for(let i of q[2])cutAt[i]=j;let t=INF;if(q[2].length){let b=g.block.slice(),goal=new Uint8Array(g.n);for(let i of q[2])b[i]=1;for(let i=0;i<g.n;i++)goal[i]=c.owner[i]===q[6];let r=this.route.run(q[0],q[1],b,budget,goal);if(r)t=P.eta(r.length,q[3],q[4],q[5]);}close[j]=t;}}
c.fields=fields;c.enemy=enemy;c.cutAt=cutAt;c.close=close;c.slashes=s.pendingSlashes.filter(z=>z.by!==c.me.playerId);c.topo=this.topo??(this.topo=P.topology(g,budget.end));let bestRival=Math.max(...s.players.filter((_,j)=>j!==seat).map(q=>q.score));c.riskScale=c.me.score>bestRival+g.n*.07?1.25:c.me.score<bestRival-g.n*.05?.8:1;c.rankWeight=s.players.map((q,j)=>j===seat?0:0.35+0.45*Math.exp(-(bestRival-q.score)/Math.max(15,g.n*.08)));}
items(c){let {g,s,ps,seat,p,fields,remain,budget}=c;let fx=effects(g,s,c.owner,ps,seat,budget.end),avg=a=>a[2]?a[1]/a[2]:0;c.items=[];c.itemAt=Array(g.n);let growth=Math.max(.7,Math.min(2,(c.me.area-9)/Math.max(1,s.turn)*2+1));for(let it of [...s.items,...s.upcomingItems]){let fp=[],size=['saber','megabomb'].includes(it.type)?2:1;for(let y=it.y;y<it.y+size;y++)for(let x=it.x;x<it.x+size;x++)if(x>=0&&x<g.w&&y>=0&&y<g.h&&!g.block[y*g.w+x])fp.push(y*g.w+x);if(!fp.length)continue;let warn=s.upcomingItems.includes(it)?Math.max(1,it.turn-s.turn+1):0;let ts=fields.map(f=>Math.max(warn,Math.min(...fp.map(i=>f[i]))));let race=Math.min(...ts.filter((_,j)=>j!==seat)),t=ts[seat],left=remain-t;let val=0;switch(it.type){case 'saber':val=left>=fx.saber[4]?(fx.saber[1]+.5*fx.saber[2]+s.rules.breakBonus*.3*fx.saber[3])/Math.max(1,fx.saber[0]):0;break;case 'bomb':val=fx.bomb_ties.reduce((a,b)=>a+avg(b),0)/Math.max(1,fx.bomb_ties.length)*.85;break;case 'megabomb':val=fx.mega_static.reduce((a,b)=>a+avg(b),0)*.6;break;case 'wing':val=Math.max(0,Math.min(left,fx.wing[0]/Math.max(1,fx.wing[1])))*growth*1.6;break;case 'hourglass':val=fx.hourglass.reduce((a,b)=>a+b[1]/b[2]*Math.min(Math.max(0,left),b[3]/b[4])*growth*c.rankWeight[b[0]],0);break;}let o={...it,fp,warn,race,t,val:Math.max(0,val),id:c.items.length};c.items.push(o);for(let i of fp)(c.itemAt[i]??=[]).push(o);} }
position(c,i,claimed=null){let {g,own,enemy}=c,x=i%g.w,y=Math.floor(i/g.w),total=0,free=0;for(let a=Math.max(0,x-4);a<=Math.min(g.w-1,x+4);a++)for(let b=Math.max(0,y-4);b<=Math.min(g.h-1,y+4);b++){let j=b*g.w+a;if(!g.block[j]){free++;if(!own[j]&&!claimed?.has(j))total+=1;}}let frontier=0;for(let k=0;k<4;k++){let j=g.adj[i*4+k];if(j>=0&&!g.block[j]&&!own[j]&&!claimed?.has(j))frontier++;}return total/Math.max(1,free)*3+frontier*.45-Math.max(0,3-enemy[i])*.45;}
score(c,path,tag){let {g,p,own,tr,ob,tb,owner,budget,s,remain,enemy}=c;if(!path?.length||!budget.ok()||!this.legal(c,path.slice(0,p[5]?2:1)))return null;budget.work++;let i=p[0],k=p[1],trail=new Set(p[2]),bits=tb,seen=new Set(),pick=new Set(),cuts=new Set(),risk=0,cutRisk=0,slack=INF,slashRisk=false,area=0,damage=0,item=0,combat=0,claimed=null,closed=false,exposure=p[2].map(j=>[j,0]),T=P.eta(path.length,0,0,p[5]);if(T>remain||path.length>100)return null;for(let z=0;z<path.length;z++){let a=path[z];if(k>=0&&a===(k+2)%4)return null;i=g.adj[i*4+a];k=a;if(i<0||g.block[i]||c.occ[i]||trail.has(i)||seen.has(i))return null;seen.add(i);let at=P.eta(z+1,0,0,p[5]);if(own[i]){if(trail.size){if(z!==path.length-1)return null;closed=true;}}else{trail.add(i);bits|=1n<<BigInt(i);exposure.push([i,at]);if(trail.size>s.rules.maxTrail)return null;}
if(at===1&&enemy[i]<=1)risk+=3.2;else if(at<=3&&enemy[i]<=at)risk+=.3;
for(let o of c.itemAt[i]??[]){if(pick.has(o.id)||at<o.warn)continue;pick.add(o.id);let race=o.race-at,prob=race>1?1:race>=0?.75:Math.max(.08,.45+race*.07);if(o.type==='saber'&&remain-at<Math.max(s.rules.saberDelayTurns,s.rules.saberDelayTurns?Math.ceil(2500/s.tickInterval):0))continue;item+=o.val*prob*(1+(.18*(race<=3&&race>=-2)));}
let j=c.cutAt[i];if(j>=0&&!cuts.has(j)&&at<=c.close[j]+1){cuts.add(j);combat+=(s.rules.breakBonus+Math.min(14,c.ps[j][2].length*.3)+4)*(.65+.35*c.rankWeight[j])*(at<c.close[j]?1:.5);}}
if(trail.size&&!closed&&tag!=='terminal')return null;if(T<remain&&(this.degree[i]<2||(this.coreDepth[i]>0&&this.coreDepth[i]>=this.coreDepth[p[0]])))return null;if(closed){let cap=P.floodBits(g,ob,bits);claimed=new Set(cap);area=cap.length;for(let j of cap){let a=c.ps.findIndex(q=>q[6]===owner[j]);if(a>=0&&a!==c.seat)damage+=c.rankWeight[a];}}
for(let [j,at] of exposure){let e=enemy[j],margin=e-T;slack=Math.min(slack,margin);if(e<=T){let delay=Math.max(0,T-Math.max(e,at));cutRisk=Math.max(cutRisk,Math.min(.93,.22+.075*delay+(e<=at? .1:0)));}else if(e<=T+2)cutRisk=Math.max(cutRisk,.09);let y=Math.floor(j/g.w);for(let z of c.slashes){let sweep=z.turn-s.turn;if(sweep>=at&&sweep<T&&y>=z.rows[0]&&y<=z.rows[1])slashRisk=true;}}
// Prospective enemy Hourglass: target ranking by area excluding picker, uncertainty from race.
if(exposure.length&&remain-T<Math.max(...s.rules.freezeTurns)){for(let o of c.items)if(o.type==='hourglass'&&o.race<T&&o.race<o.t+1){// public area bound; exact picker not predicted
let targets=s.players.filter((q,j)=>j!==c.seat&&q.area>c.me.area).length;if(targets<=s.rules.freezeTargets)cutRisk=Math.max(cutRisk,.35);}}
if(slashRisk)cutRisk=.96;let pos=remain-T>5?this.position(c,i,claimed):0,repeat=this.history.slice(-10).filter(j=>j===i).length;let gain=area+damage+item+combat;let loss=cutRisk*c.riskScale*(area+damage+Math.min(18,4+p[2].length*.35)+s.rules.stunTurns*.75);let small=area>0&&area<=2&&!item&&!combat&&remain>15?2.2:0;let utility=(gain-loss-risk-small+pos*(gain>0?.8:.25)-repeat*.8)/Math.pow(T+2,.84);if(!closed&&exposure.length)utility-=1.8;let collision=collisionRisk(c,path);utility-=collision*(Math.max(0,utility)+1.5+Math.min(12,p[2].length*.35));return {path,tag,utility,T,area,damage,item,combat,slack,cutRisk,slashRisk,collision,end:i};}
}
module.exports={Core,Search,Budget,rawFallback,trappedReset,DIR,P,collisionFields,collisionRisk};

};
__modules["./regional.cjs"]=function(module,exports,require){
'use strict';
// Bounded simple paths: distinct initial headings, graph-distance bands, and terminal anchors.
// No wall enclosure assumption: all capture and risk evaluated by Core.score.
const {P}=require('./core.cjs');
class Regional{
 constructor(g){this.g=g;this.q=new Int32Array(g.n);this.d=new Int32Array(g.n);this.par=new Int32Array(g.n);this.dir=new Int8Array(g.n);this.a=new Float32Array(g.n);this.b=new Float32Array(g.n);}
 path(j,start){let a=[];while(j!==start){a.push(this.dir[j]);j=this.par[j];}return a.reverse();}
 // Dynamic potential diffuses through actual walkable graph, not Euclidean windows.
 potential(c){let {g,own,owner,budget}=c;let a=this.a,b=this.b;for(let i=0;i<g.n;i++)a[i]=g.block[i]?0:own[i]?0:owner[i]<0?1:1.15;for(let r=0;r<4;r++){budget.check();for(let i=0;i<g.n;i++){if(g.block[i]){b[i]=0;continue;}let sum=0,n=0;for(let k=0;k<4;k++){let j=g.adj[i*4+k];if(j>=0&&!g.block[j]){sum+=a[j];n++;}}b[i]=.45*a[i]+.55*sum/Math.max(1,n);}[a,b]=[b,a];}return a;}
 outbound(c,core,limit=18){let {g,p,own,block,budget,remain}=c,{q,d,par,dir}=this,starts=[],potential=this.potential(c),max=Math.min(30,remain+Math.min(remain,p[5]),c.s.rules.maxTrail-p[2].length+1),outside=!own[p[0]]||p[2].length>0;for(let first=0;first<4;first++){budget.check();if(p[1]>=0&&first===(p[1]+2)%4)continue;let v=g.adj[p[0]*4+first];if(v<0||block[v]||outside&&own[v])continue;d.fill(-1);d[p[0]]=0;d[v]=1;par[v]=p[0];dir[v]=first;q[0]=v;let tail=1,chosen=new Map();for(let head=0;head<tail;head++){if((head&127)===0)budget.check();let u=q[head],depth=d[u];if(!own[u]&&core.coreDepth[u]===0){let band=depth<=3?0:depth<=7?1:depth<=13?2:depth<=21?3:4;let value=potential[u]*2+core.degree[u]*.16+Math.min(c.enemy[u],20)*.035-(core.history.includes(u)?.6:0);let a=chosen.get(band)??[];if(a.length<3||value>a.at(-1).value){a.push({u,value,depth});a.sort((x,y)=>y.value-x.value||y.depth-x.depth);if(a.length>3)a.pop();chosen.set(band,a);}}if(depth>=max)continue;for(let k=0;k<4;k++){let j=g.adj[u*4+k];if(j<0||block[j]||d[j]>=0||(!own[u]&&own[j]))continue;d[j]=depth+1;par[j]=u;dir[j]=k;q[tail++]=j;}}
 for(let [band,a] of chosen){for(let [rank,o] of a.entries())starts.push({band,rank,first,score:o.value,path:this.path(o.u,p[0])});}}
 // Interleave path lengths and initial directions; don't spend entire budget on one corridor.
 starts.sort((a,b)=>a.rank-b.rank||a.band-b.band||b.score-a.score);return starts.slice(0,limit).map(x=>x.path);}
 returns(c,prefix=[],limit=5){let {g,p,own,block,budget,remain}=c,{q,d,par,dir}=this,b=block.slice(),start=p[0],heading=p[1],len=p[2].length,outside=!own[start]||len>0;let seen=new Set([start]);for(let [i,k] of prefix.entries()){if(heading>=0&&k===(heading+2)%4)return [];let j=g.adj[start*4+k];if(j<0||b[j]||seen.has(j))return [];seen.add(j);start=j;heading=k;if(own[j]){if(outside)return [prefix.slice(0,i+1)];}else{outside=true;b[j]=1;if(++len>c.s.rules.maxTrail)return [];}}if(!outside)return prefix.length?[prefix]:[];b[start]=1;let max=Math.min(100-prefix.length,c.s.rules.maxTrail-len+1,remain+Math.min(remain,p[5])-prefix.length);if(max<=0)return [];let groups=[];for(let first=0;first<4;first++){budget.check();if(heading>=0&&first===(heading+2)%4)continue;let v=g.adj[start*4+first];if(v<0||b[v])continue;d.fill(-1);d[start]=0;d[v]=1;par[v]=start;dir[v]=first;let found=[],tail=0,short=Infinity;groups.push(found);if(own[v]){found.push({v,path:prefix.concat(first)});continue;}q[tail++]=v;for(let head=0;head<tail;head++){if((head&63)===0)budget.check();let u=q[head];if(d[u]>=max||d[u]>=short+5)continue;for(let k=0;k<4;k++){let j=g.adj[u*4+k];if(j<0||b[j]||d[j]>=0)continue;d[j]=d[u]+1;par[j]=u;dir[j]=k;if(own[j]){short=Math.min(short,d[j]);found.push({v:j,path:prefix.concat(this.path(j,start))});if(found.length>=4)break;}else q[tail++]=j;}if(found.length>=4)break;}}
 let routes=[],anchors=new Set(),deferred=[];for(let i=0;i<4;i++)for(let a of groups){let r=a[i];if(!r)continue;if(anchors.has(r.v))deferred.push(r.path);else{anchors.add(r.v);routes.push(r.path);}}return routes.concat(deferred).slice(0,limit);}
}
module.exports={Regional};

};
__modules["./proteus.cjs"]=function(module,exports,require){
'use strict';
const {Core,Budget,rawFallback,trappedReset,DIR,P,collisionRisk}=require('./core.cjs');const {performance}=require('node:perf_hooks');
const {Regional}=require('./regional.cjs');
class Proteus extends Core{
// Emergency only: a one-cell corridor with its single permitted forward cell occupied.
// Practice engine resolves collision with stun + heading reset, so this can break a permanent block.
// The action is schema-valid but collision is an engine reject; do not use as ordinary combat.
occupiedDeadlock(s,p){if(p.stun||p.freeze||!p.trail.length||s.config.maxTurns-s.turn<=(s.rules.collisionStunTurns??2)+3)return null;let k0=DIR.indexOf(p.lastDir);if(k0<0)return null;let wall=new Set(s.obstacles.map(o=>o.y*s.width+o.x)),occ=new Set(s.players.filter(q=>q.playerId!==p.playerId).map(q=>q.y*s.width+q.x)),options=[];
 for(let k=0;k<4;k++){if(k===(k0+2)%4)continue;let x=p.x+[0,1,0,-1][k],y=p.y+[-1,0,1,0][k],i=y*s.width+x;if(x>=0&&y>=0&&x<s.width&&y<s.height&&!wall.has(i))options.push({k,i});}
 if(options.length!==1||!occ.has(options[0].i))return null;
 let key=[s.width,s.height,p.playerId,p.x,p.y,p.lastDir,options[0].i].join(':');let old=this.blockedEscape;let count=old&&old.key===key&&old.turn+1===s.turn?old.count+1:1;this.blockedEscape={key,turn:s.turn,count};return count>=3?DIR[options[0].k]:null;
}


 decide(s,ms=60,playerId=process.env.PLAYER_ID){const start=performance.now(),me=s.players.find(p=>p.playerId===playerId);if(!me)return null;
 // Confirm collision from public counter, never infer it just from position/POST timeout.
 if(this.guardTurn!==undefined&&(s.turn<this.guardTurn||this.guardPlayer!==playerId)){this.attempt=null;this.guard=null;}this.guardTurn=s.turn;this.guardPlayer=playerId;
 const a=this.attempt,near=(q,x,y)=>Math.abs(q.x-x)+Math.abs(q.y-y)<=1;
 if(this.guard&&(me.x!==this.guard.x||me.y!==this.guard.y||s.turn>this.guard.until))this.guard=null;
 if(a&&!a.collisionSeen&&s.turn>a.turn&&s.turn<=a.turn+Math.max(3,(s.rules.collisionStunTurns??2)+1)&&!me.lastDir&&Number.isInteger(me.stats?.collisions)&&Number.isInteger(a.collisions)&&me.stats.collisions===a.collisions+1){
  let failed=a.steps.find(z=>z.x===me.x&&z.y===me.y);if(failed){let rivals=s.players.filter(q=>q.playerId!==playerId&&near(q,failed.tx,failed.ty));if(rivals.length){const old=this.guard,streak=old&&old.x===me.x&&old.y===me.y&&rivals.some(q=>old.rivals.includes(q.playerId))?(old.streak??1)+1:1;this.guard={x:me.x,y:me.y,tx:failed.tx,ty:failed.ty,k:failed.k,rivals:rivals.map(q=>q.playerId),until:s.turn+6,streak,yielded:false};a.collisionSeen=true;}}
 }
 this.avoidMask=0;if(!me.stun&&!me.freeze&&this.guard){let z=this.guard,qs=s.players.filter(q=>z.rivals.includes(q.playerId)&&near(q,z.tx,z.ty)&&!q.stun&&!q.freeze);if(qs.length){let mask=0;for(let k=0;k<4;k++){let x=me.x+[0,1,0,-1][k],y=me.y+[-1,0,1,0][k];if(qs.some(q=>near(q,x,y)))mask|=1<<k;}
  // Escape both shared destinations of a diagonal pair if a legal non-shared move exists.
  if(mask&&rawFallback(s,me,mask)!=='stay')this.avoidMask=mask;else{
   const shared=qs.length===1&&Math.abs(qs[0].x-me.x)+Math.abs(qs[0].y-me.y)===2;
   const legal=[];if(shared)for(let k=0;k<4;k++)if(rawFallback(s,me,15^(1<<k))===DIR[k])legal.push({k,cell:(me.y+[-1,0,1,0][k])*s.width+me.x+[0,1,0,-1][k]});
   if(shared&&legal.length>=2&&legal.every(v=>mask&(1<<v.k))){legal.sort((a,b)=>a.cell-b.cell);const k=(me.index<qs[0].index?legal[0]:legal.at(-1)).k;this.avoidMask=15^(1<<k);}
   else if(shared&&legal.length===1&&(mask&(1<<legal[0].k))&&z.streak>=2&&!z.yielded&&((me.index>qs[0].index)===(z.streak%2===0))){z.yielded=true;this.old=null;this.attempt=null;this.info={tag:'collision-yield-once'};return 'stay';}
   else if(rawFallback(s,me,1<<z.k)!=='stay')this.avoidMask=1<<z.k;
  }
 }}
 const action=this.choose(s,Math.max(0,ms-(performance.now()-start)),playerId);
 if(action!==null){let x=me.x,y=me.y,steps=[];for(let d of (Array.isArray(action)?action:[action])){let k=DIR.indexOf(d);if(k<0)break;let tx=x+[0,1,0,-1][k],ty=y+[-1,0,1,0][k];steps.push({x,y,k,tx,ty});x=tx;y=ty;}this.attempt=steps.length?{turn:s.turn,collisions:me.stats?.collisions,steps}:null;}
 return action;}
 choose(s,ms=60,playerId=process.env.PLAYER_ID){let start=performance.now(),seat=s.players.findIndex(p=>p.playerId===playerId),me=s.players[seat];if(!me)return null;let fallback=rawFallback(s,me,this.avoidMask);if(fallback===null){this.blockedEscape=null;return null;}if(fallback==='stay'&&!this.avoidMask){let reset=trappedReset(s,me);if(reset){this.old=null;this.blockedEscape=null;this.info={tag:'trapped-reset'};return reset;}let escape=this.occupiedDeadlock(s,me);if(escape){this.old=null;this.blockedEscape=null;this.info={tag:'occupied-deadlock-reset'};return escape;}}else this.blockedEscape=null;let budget=new Budget(ms,start),best=null,inc=null,c,reason='fallback';try{budget.check();c=this.prepare(s,seat,budget);fallback=this.shieldFallback(c,fallback);let {g,p,own,block,remain}=c;let emergency=null;if(p[2].length||!own[p[0]]){emergency=this.returnPath(c);if(emergency?.length&&this.legal(c,emergency.slice(0,p[5]?2:1))){let a=emergency.slice(0,p[5]?2:1).map(k=>DIR[k]);if(collisionRisk(c,emergency)<=collisionRisk(c,(Array.isArray(fallback)?fallback:[fallback]).map(k=>DIR.indexOf(k)).filter(k=>k>=0)))fallback=a.length>1?a:a[0];reason='return';}}
 if(!this.avoidMask&&!emergency&&p[2].length){let reset=this.recoverLostAnchor(c);if(reset){this.old=null;this.info={tag:'lost-anchor-reset'};return reset;}}
 this.threat(c);this.items(c);if(this.regional?.g!==g)this.regional=new Regional(g);let known=new Set();let consider=(path,tag)=>{if(!path?.length||!budget.ok())return;let key=path.join('');if(known.has(key))return;known.add(key);let v=this.score(c,path,tag);if(v&&(!best||v.utility>best.utility))best=v;return v;};let offer=(prefix,tag)=>{if(!budget.ok())return;let path=this.returnPath(c,prefix);consider(path,tag);};
 if(emergency){consider(emergency,'close');for(let path of this.regional.returns(c,[],6))consider(path,'multi-close');}
 if(this.old?.expected===p[0]&&this.old.path.length){inc=consider(this.old.path,'incumbent');}
 // BFS tree, path targets include all footprint cells. Copy path before route scratch reused.
 let tree=this.search.run(p[0],p[1],block,budget,null,Math.min(36,remain*2));let targets=[];for(let o of c.items){let j=o.fp.reduce((a,b)=>tree.dist[b]>=0&&(a<0||tree.dist[b]<tree.dist[a])?b:a,-1);if(j>=0&&tree.dist[j]>0){let eta=P.eta(tree.dist[j],0,0,p[5]);if(eta>=o.warn&&eta<=remain)targets.push({j,path:tree.path(j),value:o.val/(eta+2)*(eta<=o.race+2?1:.3),tag:'item'});}}
 for(let j=0;j<g.n;j++)if(c.cutAt[j]>=0&&tree.dist[j]>0&&tree.dist[j]<=12){let t=P.eta(tree.dist[j],0,0,p[5]);if(t<=c.close[c.cutAt[j]]+1)targets.push({j,path:tree.path(j),value:(s.rules.breakBonus+5)/(t+2),tag:'cut'});}
 targets.sort((a,b)=>b.value-a.value);for(let o of targets.slice(0,14)){if(!budget.ok())break;offer(o.path,o.tag);if(remain<12)consider(o.path,'terminal');}
 // NOVA graph-first planning, with independent return anchors.
 for(let prefix of this.regional.outbound(c,this,18)){if(!budget.ok())break;for(let path of this.regional.returns(c,prefix,4))consider(path,'regional');}
 // Frontier transitions via directed tree, plus immediate outward routes. Score openness and travel.
 let fronts=[];if(!p[2].length&&own[p[0]]){for(let j=0;j<g.n;j++){let d=tree.dist[j];if(!own[j]||d<0||d>24)continue;let path=tree.path(j);let z=p[0],valid=true;for(let k of path){z=g.adj[z*4+k];if(!own[z]){valid=false;break;}}if(!valid)continue;let heading=path.length?path.at(-1):p[1];for(let k=0;k<4;k++){let x=g.adj[j*4+k];if(x<0||block[x]||own[x]||(heading>=0&&k===(heading+2)%4))continue;let v=this.position(c,x)*1.5-d*.13+Math.min(10,c.enemy[x])*.10;fronts.push({path,k,v});}}fronts.sort((a,b)=>b.v-a.v);fronts=fronts.slice(0,5);}else fronts=[0,1,2,3].filter(k=>p[1]<0||k!==(p[1]+2)%4).map(k=>({path:[],k,v:0}));
 // Diverse lengths and bends: short returns, rectangular excursions, non-rectangular target routes.
 let lengths=c.topo[4]/Math.max(1,g.n)>.55?[1,3,6]:[1,3,5];for(let len of lengths){for(let f of fronts){if(!budget.ok())break;let prefix=f.path.concat(Array(len).fill(f.k));offer(prefix,'expand');if(len>1){for(let side of [-1,1]){if(!budget.ok())break;let a=(f.k+side+4)%4;for(let n of [Math.max(2,Math.floor(len/2)),len]){if(!budget.ok())break;offer(prefix.concat(Array(n).fill(a)),'bend');}}}}}
 if(!p[2].length&&(!best||best.utility<.4)){for(let f of fronts){if(!budget.ok())break;consider(f.path,'transition');}}
 if(inc&&best&&inc.utility>=best.utility*.9&&inc.utility>0)best=inc;
 }catch(e){if(!(e instanceof P.Expired))throw e;reason='budget_'+reason;}
 if(best&&c){let path=best.path.slice(0,c.p[5]?2:1);if(this.legal(c,path)){let i=c.p[0];for(let k of path)i=c.g.adj[i*4+k];this.old={expected:i,path:best.path.slice(path.length)};this.info={...best,path:undefined,work:budget.work};let a=path.map(k=>DIR[k]);return a.length>1?a:a[0];}}
 this.old=null;if(fallback==='stay'&&!this.avoidMask){let reset=trappedReset(s,me);if(reset){this.info={tag:'trapped-reset',work:budget.work};return reset;}}this.info={tag:reason,work:budget.work};return fallback;}
}
module.exports={Proteus};

};
__modules["./api.cjs"]=function(module,exports,require){
'use strict';
const {Proteus}=require('./proteus.cjs'),{performance}=require('node:perf_hooks');const bot=new Proteus();
function decide(s,budgetMs=60){let a=bot.decide(s,budgetMs);if(s.turn%10===0&&a!==null){let i=bot.info??{};console.log(JSON.stringify({turn:s.turn,a,tag:i.tag,u:i.utility,area:i.area,item:i.item,combat:i.combat,risk:i.cutRisk,T:i.T,work:i.work}));}return a;}
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
// M7 technical adapter only. The strategy and exported decide are unchanged.
// M8.1 experimental transport: observed turn-window bound + conservative ambiguity guard.
// A fixed tick is a scheduling estimate, not an atomic expected-turn contract.
function transportAction(s,me,a){
 if(!me||me.stun||me.freeze)return null;
 if(a===null)return null;
 const ds=Array.isArray(a)?a:[a],dirs=['up','right','down','left'];
 if(a==='stay')return a;
 if(!ds.length||ds.length>1+Number(me.wing>0))return 'stay';
 let x=me.x,y=me.y,k=dirs.indexOf(me.lastDir);const walls=new Set(s.obstacles.map(o=>o.y*s.width+o.x));
 for(const d of ds){const q=dirs.indexOf(d);if(q<0||k>=0&&q===(k+2)%4)return 'stay';x+=[0,1,0,-1][q];y+=[-1,0,1,0][q];if(x<0||y<0||x>=s.width||y>=s.height||walls.has(y*s.width+x))return 'stay';k=q;}
 return a;
}
// M8.1 experimental transport: observed turn-window bound + conservative ambiguity guard.
// A fixed tick is a scheduling estimate, not an atomic expected-turn contract.
async function main(){
 const {API_URL,GAME_ID,PLAYER_ID,PLAYER_TOKEN}=process.env;
 if(!API_URL||!GAME_ID||!PLAYER_ID||!PLAYER_TOKEN)throw Error('missing API environment');
 const base=API_URL.replace(/\/$/,'')+'/game/'+encodeURIComponent(GAME_ID);
 let last=-1,lastPost=-Infinity,prev=null,openLB=-Infinity,windowTurn=-1;
 async function req(path,body,timeout){
  if(timeout<1)throw Error('budget exhausted');
  const o={redirect:'error',signal:AbortSignal.timeout(Math.floor(timeout)),headers:{'Content-Type':'application/json','x-player-token':PLAYER_TOKEN}};
  if(body!==undefined){o.method='POST';o.body=JSON.stringify(body);}
  const r=await fetch(base+path,o);if(!r.ok){r.body?.cancel().catch(()=>{});throw Object.assign(Error('HTTP '+r.status),{httpStatus:r.status});}return r.json();
 }
 function observe(st,sent){
  if(st.status==='playing'&&st.currentTurn!==windowTurn){
   openLB=prev&&(prev.status!=='playing'||prev.turn+1===st.currentTurn)?prev.sent:-Infinity;
   if(!prev&&last<0){last=st.currentTurn;console.log(last+' startup guard');}
   windowTurn=st.currentTurn;
  }
  prev={status:st.status,turn:st.currentTurn,sent};
 }
 while(true){
  const start=performance.now();let sent=start;
  try{
   const st=await req('/status',undefined,70);if(st.status==='finished')return;observe(st,sent);
   const tick=Number(st.tickInterval);const deadline=Math.min(start+200,openLB+tick);
   const left=()=>deadline-performance.now();
   if(st.status==='playing'&&st.currentTurn>last&&Number.isFinite(tick)&&tick>0&&left()>40&&performance.now()-lastPost>=50){
    const s=await req('/state',undefined,Math.min(55,left()-35));
    if(s.turn!==st.currentTurn||(s.currentTurn!==undefined&&s.currentTurn!==s.turn)){await sleep(5);continue;}
    s.tickInterval=tick;s.currentTurn=s.turn;
    const me=s.players.find(p=>p.playerId===PLAYER_ID);if(!me)throw Error('player missing');
    if(me.stun||me.freeze)last=s.turn;
    else if(left()>30){
     let a;try{a=decide(s,Math.max(0,Math.min(60,left()-40)));}catch(e){console.log(s.turn+' decide exception '+String(e).slice(0,100));bot.old=null;a=__load('./core.cjs').rawFallback(s,me);}
     const safe=transportAction(s,me,a);if(safe!==a)console.log(s.turn+' invalid action blocked');a=safe;
     if(a!==null&&left()>25){
      sent=performance.now();const check=await req('/status',undefined,Math.min(20,left()-20));if(check.status==='finished')return;observe(check,sent);
      if(check.status!=='playing'||check.currentTurn!==s.turn){last=Math.max(last,s.turn);console.log(s.turn+' stale decision discarded');await sleep(5);continue;}
      if(left()>20&&performance.now()-lastPost>=50){
       last=s.turn;lastPost=performance.now();
       const path='/player/'+encodeURIComponent(PLAYER_ID)+(a==='stay'?'/stay':'/move'),body=a==='stay'?{}:Array.isArray(a)?{directions:a}:{direction:a};
       try{
        const ack=await req(path,body,Math.min(80,left()));
        if(ack.success!==true||!Number.isInteger(ack.turn)||ack.turn<s.turn+1)throw Error('ambiguous acknowledgement');
        if(ack.turn!==s.turn+1){last=Math.max(last,ack.turn-1);console.log(s.turn+' POST crossed turn '+ack.turn);}
        console.log(s.turn+' '+a+' '+Math.round(performance.now()-start)+'ms');
       }catch(e){
        // Practice server checks these statuses before queueing. Never retry this turn.
        if([400,401,403,404,409,429].includes(e.httpStatus))console.log(s.turn+' POST rejected '+e.httpStatus);
        else{last=Math.max(last,s.turn+2);console.log(s.turn+' POST uncertain; quarantine through '+(s.turn+2)+' '+String(e).slice(0,100));}
       }
      }
     }
    }
   }
  }catch(e){console.log('GET/state '+String(e).slice(0,100));}
  await sleep(25);
 }
}

module.exports={decide,main,bot};

};
module.exports=__load("./api.cjs");if(require.main===module)module.exports.main().catch(e=>{console.error(String(e));process.exitCode=1;});