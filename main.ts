import{mkdirSync as M,readdirSync as D,readFileSync as R,writeFileSync as W}from'node:fs';
import{join as J}from'node:path';
const F='URFDLB',T=2187,H=2048,S=495,K=64430,P=40320,Z=24,U8=Uint8Array,U16=Uint16Array,U32=Uint32Array,I32=Int32Array;
const u8=n=>new U8(n),u16=n=>new U16(n),u32=n=>new U32(n),i32=n=>new I32(n),mn=Math.min;
const CF=[8,9,20,6,18,38,0,36,47,2,45,11,29,26,15,27,44,24,33,53,42,35,17,51],EF=[5,10,7,19,3,37,1,46,32,16,28,25,30,43,34,52,23,12,21,41,50,39,48,14];
const CC='URF UFL ULB UBR DFR DLF DBL DRB'.split(' '),EC='UR UF UL UB DR DF DL DB FR FL BL BR'.split(' ');
const hx=s=>s.split(' ').map(r=>[...r].map(c=>parseInt(c,16)));
const BCP=hx('30124567 41207563 15230467 01235674 02634157 01374526'),BCO=hx('00000000 20011002 12002100 00000000 01200210 00120021');
const BEP=hx('3012456789ab 8123b56749a0 0923486715ab 0123567489ab 01a34597826b 012b456a8937'),BEO=hx('000000000000 000000000000 010001001100 000000000000 000000000000 000100010011');
const mk=()=>[U8.from([0,1,2,3,4,5,6,7]),u8(8),U8.from([0,1,2,3,4,5,6,7,8,9,10,11]),u8(12)];
const ml=(a,b)=>{let p=u8(8),o=u8(8),e=u8(12),f=u8(12),i=0,x;for(;i<8;i++)x=b[0][i],p[i]=a[0][x],o[i]=(a[1][x]+b[1][i])%3;for(i=0;i<12;i++)x=b[2][i],e[i]=a[2][x],f[i]=(a[3][x]^b[3][i])&1;return[p,o,e,f]};
const ivC=c=>{let p=u8(8),o=u8(8),e=u8(12),f=u8(12),i=0,x;for(;i<8;i++)x=c[0][i],p[x]=i,o[x]=(3-c[1][i])%3;for(i=0;i<12;i++)x=c[2][i],e[x]=i,f[x]=c[3][i];return[p,o,e,f]};
const iS=c=>{for(let i=0;i<8;i++)if(c[0][i]-i||c[1][i])return 0;for(let i=0;i<12;i++)if(c[2][i]-i||c[3][i])return 0;return 1};
const tF=c=>{let o=u8(54),i=0,n;for(;i<6;i++)o[9*i+4]=i;for(i=0;i<8;i++)for(n=0;n<3;n++)o[CF[i*3+(n+c[1][i])%3]]=F.indexOf(CC[c[0][i]][n]);for(i=0;i<12;i++)for(n=0;n<2;n++)o[EF[i*2+(n+c[3][i])%2]]=F.indexOf(EC[c[2][i]][n]);return o};
const fA=a=>{let c=mk(),i=0,o,j;for(;i<8;i++){for(o=0;o<3&&a[CF[i*3+o]]&&a[CF[i*3+o]]-3;o++);c[0][i]=CC.indexOf(F[a[CF[i*3+o]]]+F[a[CF[i*3+(o+1)%3]]]+F[a[CF[i*3+(o+2)%3]]]);c[1][i]=o}for(i=0;i<12;i++){let x=F[a[EF[i*2]]],y=F[a[EF[i*2+1]]];j=EC.indexOf(x+y);o=0;if(j<0)j=EC.indexOf(y+x),o=1;c[2][i]=j;c[3][i]=o}return c};
const fF=s=>{let a=u8(54),i=0;for(;i<54;i++)a[i]=F.indexOf(s[i]);return fA(a)};
const MC=[];for(let f=0;f<6;f++){let q=[U8.from(BCP[f]),U8.from(BCO[f]),U8.from(BEP[f]),U8.from(BEO[f])],u=mk(),p=0;for(;p<3;p++)MC.push(u=ml(u,q))}
const aM=(c,m)=>{for(let x of m)c=ml(c,MC[x]);return c};
const smp=ms=>{let o=[],m,p,a,b,w;for(m of ms){if(o.length){p=o.at(-1);a=p/3|0;b=m/3|0;if(a==b){w=(p%3+m%3+2)%4;o.pop();if(w)o.push(a*3+w-1);continue}}o.push(m)}return o};
const mN=m=>F[m/3|0]+['','2',"'"][m%3],iM=m=>(m/3|0)*3+2-m%3;
const FB=[[[0,1,0],[1,0,0],[0,0,1]],[[1,0,0],[0,0,-1],[0,-1,0]],[[0,0,1],[1,0,0],[0,-1,0]],[[0,-1,0],[1,0,0],[0,0,-1]],[[-1,0,0],[0,0,1],[0,-1,0]],[[0,0,-1],[-1,0,0],[0,-1,0]]];
const mm=(A,B)=>A.map(r=>[0,1,2].map(j=>r[0]*B[0][j]+r[1]*B[1][j]+r[2]*B[2][j])),mv=(A,v)=>A.map(r=>r[0]*v[0]+r[1]*v[1]+r[2]*v[2]),mt=A=>[0,1,2].map(i=>[A[0][i],A[1][i],A[2][i]]);
const MI=[[1,0,0],[0,1,0],[0,0,1]],U3=[[0,1,0],[0,0,1],[1,0,0]],F2=[[-1,0,0],[0,-1,0],[0,0,1]],U4=[[0,0,1],[0,1,0],[-1,0,0]],LR=[[-1,0,0],[0,1,0],[0,0,1]];
const FP=[],PM=new Map(),D4=[],SM=[],RM=[MI,U3,mm(U3,U3)],SFP=[],SCM=[];
for(let f=0;f<6;f++){let[n,u,v]=FB[f],r=0,c;for(;r<3;r++)for(c=0;c<3;c++){let p=[0,1,2].map(k=>n[k]+u[k]*(c-1)+v[k]*(r-1));FP.push([n,p]);PM.set(n+'|'+p,f*9+r*3+c)}}
for(let a=0,x=MI;a<2;a++,x=mm(x,F2))for(let b=0,y=MI;b<4;b++,y=mm(y,U4))for(let c=0,z=MI;c<2;c++,z=mm(z,LR))D4.push(mm(mm(x,y),z));
for(let r of RM)for(let d of D4)SM.push(mm(r,d));
for(let s=0;s<48;s++){let A=SM[s],At=mt(A),p=u8(54),m=u8(6),i=0,f,g;for(;i<54;i++)p[i]=PM.get(mv(At,FP[i][0])+'|'+mv(At,FP[i][1]));for(f=0;f<6;f++){let n=mv(A,FB[f][0]);for(g=0;g<6;g++)if(FB[g][0]+''==n+''){m[f]=g;break}}SFP.push(p);SCM.push(m)}
const cj=(c,s)=>{let x=tF(c),y=u8(54),p=SFP[s],m=SCM[s],i=0;for(;i<54;i++)y[i]=m[x[p[i]]];return fA(y)};
const SMU=u8(256),SIV=u8(16),SMV=u8(864);
for(let b=0;b<16;b++){let v=mt(D4[b])+'';for(let k=0;k<16;k++)if(D4[k]+''==v)SIV[b]=k;for(let a=0;a<16;a++){let q=mm(D4[b],D4[a])+'';for(let k=0;k<16;k++)if(D4[k]+''==q){SMU[b*16+a]=k;break}}}
for(let s=0;s<48;s++)for(let m=0;m<18;m++){let c=cj(MC[m],s)+'';for(let k=0;k<18;k++)if(MC[k]+''==c){SMV[s*18+m]=k;break}}
const CN=Array.from({length:13},()=>Array(13).fill(0));for(let n=0;n<13;n++){CN[n][0]=1;for(let k=1;k<=n;k++)CN[n][k]=CN[n-1][k-1]+CN[n-1][k]}
const gT=c=>{let v=0,i=0;for(;i<7;i++)v=v*3+c[1][i];return v},sT=(c,t)=>{let p=0,i=6,o;for(;i>=0;i--)o=t%3,t=t/3|0,c[1][i]=o,p+=o;c[1][7]=(3-p%3)%3};
const gF=c=>{let v=0,i=0;for(;i<11;i++)v=v<<1|c[3][i];return v},sF=(c,f)=>{let p=0,i=10,o;for(;i>=0;i--)o=f&1,f>>=1,c[3][i]=o,p^=o;c[3][11]=p};
const gS=c=>{let x=0,k=4,i=11;for(;i>=0&&k;i--)c[2][i]>=8?k--:x+=CN[i][k-1];return x},sS=(c,x)=>{let k=4,m=8,u=0,i=11;for(;i>=0;i--)k&&x<CN[i][k-1]?(c[2][i]=m++,k--):(k&&(x-=CN[i][k-1]),c[2][i]=u++)};
const FA=[1,1,2,6,24,120,720,5040],gP=(a,o,n)=>{let x=0,i=0,j,c,v;for(;i<n-1;i++){for(c=0,v=a[o+i],j=i+1;j<n;j++)if(a[o+j]<v)c++;x=(x+c)*(n-1-i)}return x};
const sP=(a,o,n,b,x)=>{let p=[0,1,2,3,4,5,6,7],i=0,f,q;for(;i<n;i++)f=FA[n-1-i],q=x/f|0,x%=f,a[o+i]=b+p.splice(q,1)[0]};
const M2=[0,1,2,4,7,9,10,11,13,16],QM=[3,5,6,8,12,14,15,17],Q12=[0,2,3,5,6,8,9,11,12,14,15,17],IP2=u8(18),N1=[],N2=[];
for(let m of M2)IP2[m]=1;
for(let l=0;l<7;l++){let a=[],b=[];for(let f=0;f<6;f++)if(l==6||f!=l&&f!=l-3)a.push(f*3,f*3+1,f*3+2);for(let j=0;j<10;j++){let f=M2[j]/3|0;if(l==6||f!=l&&f!=l-3)b.push(j)}N1.push(U8.from(a));N2.push(U8.from(b))}
const TM=u16(T*18),FM=u16(H*18),SLM=u16(S*18),TC=u16(T*16),FLC=u16(H*16),SLC=u16(S*16),TMC=u16(16*T*18);
const R2=u32(S*H).fill(0xffffffff),S2=u32(K),SS=u16(K),FS=u32(K*18),FT=u8(K*T).fill(10);
const CM=u16(P*10),EM=u16(P*10),S2M=u8(Z*10),CP=u8(P*Z).fill(255),EP=u8(P*Z).fill(255),MCF=u8(144),MEF=u8(216);
for(let m=0;m<18;m++)MCF.set(MC[m][0],m*8),MEF.set(MC[m][2],m*12);
{
let c1=mk(),c2=mk(),c3=mk(),um=u16(S),i,m,s,k,sl,fl,cc=0,cl,d,tw;
for(i=0;i<T;i++){sT(c1,i);for(m=0;m<18;m++)TM[i*18+m]=gT(ml(c1,MC[m]));for(s=0;s<16;s++)TC[i*16+s]=gT(cj(c1,s))}
for(s=0;s<16;s++)for(i=0;i<T;i++)for(m=0;m<18;m++)TMC[(s*T+i)*18+m]=TC[TM[i*18+m]*16+s];
for(i=0;i<H;i++){sF(c2,i);for(m=0;m<18;m++)FM[i*18+m]=gF(ml(c2,MC[m]));for(s=0;s<16;s++)FLC[i*16+s]=gF(cj(c2,s))}
for(i=0;i<S;i++){sS(c3,i);for(k=0,m=0;m<11;m++)k=k<<1|(c3[2][m]>=8)^(m>=8);um[i]=k;for(m=0;m<18;m++)SLM[i*18+m]=gS(ml(c3,MC[m]));for(s=0;s<16;s++)SLC[i*16+s]=gS(cj(c3,s))}
for(sl=0;sl<S;sl++)for(fl=0;fl<H;fl++){let rw=sl<<11|fl;if(R2[rw]!=0xffffffff)continue;cl=cc++;S2[cl]=rw;let ss=0;for(s=0;s<16;s++){let s2=SLC[sl*16+s],f2=FLC[fl*16+s]^(s>>1&1?um[s2]:0),r2=s2<<11|f2;if(r2==rw)ss|=1<<s;if(R2[r2]==0xffffffff)R2[r2]=cl<<4|SIV[s]}SS[cl]=ss}
for(cl=0;cl<K;cl++){let rw=S2[cl],sB=(rw>>>11)*18,fB=(rw&2047)*18,b=cl*18;for(m=0;m<18;m++)FS[b+m]=R2[SLM[sB+m]<<11|FM[fB+m]]}
FT[0]=0;let q=i32(1),qL=1,nq=i32(9e5);
for(d=0;d<7;d++){let nd=d+1,nL=0;for(i=0;i<qL;i++){let ix=q[i],fB=(cl=ix/T|0)*18;tw=ix-cl*T;for(m=0;m<18;m++){let p=FS[fB+m],x=p>>>4,t2=TMC[((p&15)*T+tw)*18+m],cB=x*T,ni=cB+t2;if(FT[ni]==10){FT[ni]=nd;if(d<6)nq[nL++]=ni;let ss=SS[x];if(ss-1)for(k=1;k<16;k++)if(ss&1<<k){let si=cB+TC[t2*16+k];if(FT[si]==10){FT[si]=nd;if(d<6)nq[nL++]=si}}}}}if(d<6)q=nq.slice(0,nL),qL=nL}
let nC=i32(18),nS=i32(18),nR=i32(18);
for(cl=0;cl<K;cl++){let fB=cl*18,rB=cl*T;for(m=0;m<18;m++){let p=FS[fB+m];nR[m]=p>>>4;nC[m]=nR[m]*T;nS[m]=p&15}for(tw=0;tw<T;tw++)if(FT[rB+tw]==7)for(m=0;m<18;m++){let t2=TMC[(nS[m]*T+tw)*18+m],ni=nC[m]+t2;if(FT[ni]==10){FT[ni]=8;let ss=SS[nR[m]];if(ss-1)for(k=1;k<16;k++)if(ss&1<<k){let si=nC[m]+TC[t2*16+k];if(FT[si]==10)FT[si]=8}}}}for(cl=0;cl<K;cl++){let fB=cl*18,rB=cl*T;for(m=0;m<18;m++){let p=FS[fB+m];nC[m]=(p>>>4)*T;nS[m]=p&15}for(tw=0;tw<T;tw++)if(FT[rB+tw]==10)for(m=0;m<18;m++)if(FT[nC[m]+TMC[(nS[m]*T+tw)*18+m]]==8){FT[rB+tw]=9;break}}
let tm=mk(),o8=u8(8),o4=u8(4),j,t;
for(i=0;i<P;i++){sP(tm[0],0,8,0,i);for(j=0;j<10;j++){let mc=MC[M2[j]][0];for(t=0;t<8;t++)o8[t]=tm[0][mc[t]];CM[i*10+j]=gP(o8,0,8)}sP(tm[2],0,8,0,i);for(j=0;j<10;j++){let me=MC[M2[j]][2];for(t=0;t<8;t++)o8[t]=tm[2][me[t]];EM[i*10+j]=gP(o8,0,8)}}
for(i=0;i<Z;i++){sP(tm[2],8,4,8,i);for(j=0;j<10;j++){let me=MC[M2[j]][2];for(t=0;t<4;t++)o4[t]=tm[2][me[8+t]];S2M[i*10+j]=gP(o4,0,4)}}
let bP=(pr,pm)=>{let qu=i32(P*Z),hd=0,tl=1;pr[0]=0;while(hd<tl){let cu=qu[hd++],d=pr[cu]+1,pe=cu/Z|0,s2=cu-pe*Z,pB=pe*10,sB=s2*10;for(j=0;j<10;j++){let nx=pm[pB+j]*Z+S2M[sB+j];if(pr[nx]==255)pr[nx]=d,qu[tl++]=nx}}};
bP(CP,CM);bP(EP,EM);
}
const mkV=(c,r,i,tl=[],g=0)=>{let p=R2[gS(c)<<11|gF(c)],k=p>>>4,s=p&15,t=TC[gT(c)*16+s];return[c,k,s,t,r,i,tl,FT[k*T+t],g]};
const unm=(ms,r,iv)=>{let ir=r==0?0:r==1?32:16,n=ms.length,o=Array(n),i=0;for(;i<n;i++)o[i]=iv?iM(SMV[ir*18+ms[n-1-i]]):SMV[ir*18+ms[i]];return o};
const R1=SMV.subarray(288,306),R2M=SMV.subarray(576,594),PA=new Int8Array(32),CA=u8(8),CB=u8(8),EA=u8(12),EB=u8(12);
let sN=0,sC=0,sS2=0,p2N=0,p2C=0,p2S=0;
function p2(d,tg,cp,ep,s2,ls){
if(++p2N>p2C){p2S=1;return 0}
if(CP[cp*Z+s2]>tg||EP[ep*Z+s2]>tg)return 0;
if(!tg)return 1;
let nx=N2[ls],cB=cp*10,eB=ep*10,sB=s2*10,k=0,j,m;
for(;k<nx.length;k++){j=nx[k];m=M2[j];PA[d]=m;if(p2(d+1,tg-1,CM[cB+j],EM[eB+j],S2M[sB+j],m/3|0))return 1;if(p2S)return 0}
return 0;
}
function eP2(J,v,d1,mC){
let ex=v[6].length,mD=mn(mC,J.l-1-ex-d1);if(mD<0)return;
let cA=CA,cB=CB,eA=EA,eB=EB,i=0,t,m,oC,oE,x;cA.set(v[0][0]);eA.set(v[0][2]);
for(;i<d1;i++){m=PA[i];oC=m*8;oE=m*12;for(t=0;t<8;t++)cB[t]=cA[MCF[oC+t]];for(t=0;t<12;t++)eB[t]=eA[MEF[oE+t]];x=cA;cA=cB;cB=x;x=eA;eA=eB;eB=x}
let s2=gP(eA,8,4),cp=gP(cA,0,8),hC=CP[cp*Z+s2];if(hC>mD)return;
let ep=gP(eA,0,8),hE=EP[ep*Z+s2];if(hE>mD)return;
let d2=hC>hE?hC:hE,ls=d1?PA[d1-1]/3|0:6;
p2N=0;p2C=J.l>22?6e4:mD<8?1500:2500;p2S=0;
for(;d2<=mD&&!p2S;d2++)if(p2(d1,d2,cp,ep,s2,ls)){let rw=[...PA.subarray(0,d1+d2),...v[6]],mp=smp(unm(rw,v[4],v[5]));if(mp.length<J.l&&iS(aM(J.c,mp)))J.b=mp,J.l=mp.length;break}
sN+=p2N;
}
function p1F(J,v,d,tg,cl,sy,tw,ls,mC,sb){
if(++sN>sC||J.l<=sb){sS2=1;return}
if(!tg){if(!cl&&!tw&&(!d||!IP2[PA[d-1]]))eP2(J,v,d,mC);return}
let nx=N1[ls],fB=cl*18,sB=sy*18,rm=tg-1,ex=v[6].length,k=0;
for(;k<nx.length;k++){let m=nx[k],mp=SMV[sB+m],p=FS[fB+mp],c2=p>>>4,st=p&15,t2=TMC[(st*T+tw)*18+mp];if(FT[c2*T+t2]>rm)continue;PA[d]=m;p1F(J,v,d+1,rm,c2,SMU[st*16+sy],t2,m/3|0,mC,sb);if(sS2||d+1+ex>=J.l||J.l<=sb)return}
}
function p13(J,v0,d,r1,tg,sb,c0,s0,t0,c1,s1,t1,c2,s2,t2,ls){
if(++sN>sC||J.l<=sb){sS2=1;return}
if(!r1){if(!c0&&!t0&&(!d||d==tg||!IP2[PA[d-1]]))eP2(J,v0,d,tg-d);return}
let n1=r1-1,nT=tg-d-1;if(nT<n1)return;
let ck=nT<10,nx=N1[ls],c0B=c0*18,s0B=s0*18,c1B=c1*18,s1B=s1*18,c2B=c2*18,s2B=s2*18,k=0;
for(;k<nx.length;k++){let m=nx[k],m0=SMV[s0B+m],p0=FS[c0B+m0],nc0=p0>>>4,st0=p0&15,nt0=TMC[(st0*T+t0)*18+m0];if(FT[nc0*T+nt0]>n1)continue;let m1=SMV[s1B+R1[m]],p1=FS[c1B+m1],nc1=p1>>>4,st1=p1&15,nt1=TMC[(st1*T+t1)*18+m1];if(ck&&FT[nc1*T+nt1]>nT)continue;let m2=SMV[s2B+R2M[m]],p2x=FS[c2B+m2],nc2=p2x>>>4,st2=p2x&15,nt2=TMC[(st2*T+t2)*18+m2];if(ck&&FT[nc2*T+nt2]>nT)continue;PA[d]=m;p13(J,v0,d+1,n1,tg,sb,nc0,SMU[st0*16+s0],nt0,nc1,SMU[st1*16+s1],nt1,nc2,SMU[st2*16+s2],nt2,m/3|0);if(sS2||J.l<=sb)return}
}
function sA(J){
if(iS(J.c)){J.b=[];J.l=0;return}
let ci=ivC(J.c),bc=[[J.c,0,0],[cj(J.c,16),1,0],[cj(J.c,32),2,0],[ci,0,1],[cj(ci,16),1,1],[cj(ci,32),2,1]],d1,vi,qi,qt=[];
J.v=bc.map(([c,r,i])=>mkV(c,r,i));
for(d1=0;d1<13&&J.l>22;d1++)for(vi=0;vi<6&&J.l>22;vi++){let v=J.v[vi];if(v[7]<=d1)sN=0,sC=12e4,sS2=0,p1F(J,v,0,d1,v[1],v[2],v[3],6,14,0)}
for(let[c,iv]of[[J.c,0],[ci,1]])for(let q of Q12){let qc=ml(MC[q],c),qf=q/3|0,vs=[mkV(qc,0,iv,[q]),mkV(cj(qc,16),1,iv,[SMV[288+q]]),mkV(cj(qc,32),2,iv,[SMV[576+q]])];for(let r=0;r<3;r++)if(qf%3-r)qt.push([vs[r],vs[(r+1)%3],vs[(r+2)%3]])}
J.q=qt.sort((a,b)=>a[0][7]-b[0][7]);
let bC=[3e3,3e3,3e3,3e3,3e3,3e3,1e4,4e4,1e5,2e5,28e4,32e4,24e4],qC=[2e3,2e3,2e3,2e3,2e3,2e3,6e3,14e3,32e3,65e3,85e3,75e3,0];
for(d1=0;d1<13&&J.l>14;d1++){
let k=J.l>17?1:J.l==17?.6:.28,bc1=bC[d1]*k|0,mB=mn(10,J.l-1-d1),qc1=qC[d1]*k|0,mQ=mn(9,J.l-2-d1);
if(mB>=0&&bc1)for(vi=0;vi<6&&J.l>14;vi++){let v=J.v[vi];if(v[7]<=d1)sN=0,sC=bc1,sS2=0,p1F(J,v,0,d1,v[1],v[2],v[3],6,mB,0)}
if(mQ>=0&&qc1)for(qi=0;qi<qt.length&&J.l>14;qi++){let v=qt[qi][0];if(v[7]>d1)break;sN=0;sC=qc1;sS2=0;p1F(J,v,0,d1,v[1],v[2],v[3],6,mQ,0)}
}
}
function g2T(J){
if(J.t2)return J.t2;
let vs=[];
for(let v of J.v)for(let m2 of M2){let c2=ml(MC[m2],v[0]),f2=m2/3|0;for(let q of QM){let fq=q/3|0;if(fq!=f2&&fq!=f2-3)vs.push(mkV(ml(MC[q],c2),v[4],v[5],[q,m2],0))}}
return J.t2=vs.sort((a,b)=>a[7]-b[7]);
}
function sB(J,md,tg,ds,vC,mJ){
let sp=0,d1,vi,qi;
if(md==2){let vs=g2T(J),fc=mJ*2,fs=0;for(d1 of ds){if(J.l<=tg||fs>=fc)break;let mD=mn(10,tg-2-d1);if(mD>=0)for(qi=0;qi<vs.length&&J.l>tg&&fs<fc;qi++){let v=vs[qi];if(v[7]>d1)break;sN=0;sC=mn(vC,fc-fs);sS2=0;p1F(J,v,0,d1,v[1],v[2],v[3],6,mD,tg);fs+=sN}}return fs>>1}
for(d1 of ds){if(J.l<=tg||sp>=mJ)break;
if(!md){for(vi=0;vi<(d1==tg?1:6)&&J.l>tg&&sp<mJ;vi++){let bs=vi<3?0:3,r=vi%3,a=J.v[bs+r],b=J.v[bs+(r+1)%3],c=J.v[bs+(r+2)%3];if(a[7]>d1)continue;sN=0;sC=mn(vC,mJ-sp);sS2=0;p13(J,a,0,d1,tg,tg,a[1],a[2],a[3],b[1],b[2],b[3],c[1],c[2],c[3],6);sp+=sN}}
else{for(qi=0;qi<J.q.length&&J.l>tg&&sp<mJ;qi++){let[a,b,c]=J.q[qi];if(a[7]>d1)break;sN=0;sC=mn(vC,mJ-sp);sS2=0;p13(J,a,0,d1,tg-1,tg,a[1],a[2],a[3],b[1],b[2],b[3],c[1],c[2],c[3],6);sp+=sN}}
}
return sp;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const jobs=D(I).sort().map((id,ix)=>({id,ix,c:fF(R(J(I,id,'cube.txt'),'utf8').trim()),v:[],q:[],t2:0,b:[],l:23}));
for(let j of jobs)sA(j);
let pool=26e6;
for(let[m,tg,mb,ds,vc,mj]of[[0,18,19,[13],35e4,16e5],[1,18,19,[12],55e3,11e5],[2,18,19,[7,8,9,10,11],25e3,12e5],[0,18,19,[14],4e5,16e5],[0,17,18,[13],35e4,12e5],[0,17,18,[15],16e5,35e5],[2,17,18,[12],7e4,55e5],[1,17,18,[12],5e4,1e6],[0,17,18,[14],35e4,14e5],[2,17,18,[7,8,9,10,11],25e3,12e5],[1,17,18,[13],9e4,18e5],[2,18,19,[12],65e3,35e5],[0,18,19,[14,15],9e5,35e5],[0,17,18,[16,17],1e6,35e5],[0,16,17,[13,14,15],4e5,16e5]]){
if(pool<=0)break;
for(let j of jobs.filter(x=>x.l>=mb).sort((a,b)=>b.l-a.l||a.ix-b.ix))if(pool>0&&j.l>tg)pool-=sB(j,m,tg,ds,vc,mn(mj,pool));
}
for(let j of jobs)M(J(O,j.id),{recursive:!0}),W(J(O,j.id,'solution.txt'),j.b.map(mN).join(' ')+'\n');
