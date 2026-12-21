(* Section 3. Strict inequalities away from d = 3 i + 2.
   The polynomial variables introduced by shifts are nonnegative.
   Each positivity test uses all coefficients, with exact arithmetic. *)
Module[{m,d,i,j,n,e,h,r,x,y,w,k,bin,positive,nonnegative,rise,g,f,scaled,
    baseDen,baseNum,baseB,baseRatio,p2,q2,p3,q3,edge,edgeDen,
    ell,hh,km,qm,rm,kernel,num,den,plus,minus,crit,critDen,
    u7,b7,thetaMinus,thetaPlus,lambdaDen,phi,s,coeffs,endpoints,gamma,sigma,nn,
    eta,du,ratio,nu,small,first,cubic},

  nonnegative[p_,vars_] := PolynomialQ[p,vars] &&
    AllTrue[Values[CoefficientRules[Expand[p],vars]], IntegerQ[#] && # >= 0 &];
  positive[p_,vars_] := nonnegative[p,vars] &&
    TrueQ[(p /. Thread[vars -> 0]) > 0];
  rise[z_,a_Integer] := Product[z+k,{k,0,a-1}];
  g[d_,i_] := (d-i-1)(d-i+1)(d-2i-1)(d-2i-2) - i(i+2)(d-i-2)(d-i);

  (* Lemmas 3.1 and 3.2. Divide the h-th summand by the h=0 term
     before summing. This leaves finite products of linear factors. *)
  f[2,i_,j_] := i(j+2)+2;
  f[3,i_,j_] := 2(i+3) f[2,i,j]+i(i+1)(j+1)(j+2);
  scaled[m_Integer,i_,j_] := (m-1)! rise[i+2,m-1] Total[
    Table[rise[i,h] rise[j+1,h]/(h! rise[i+2,h]),{h,0,m-1}]];
  baseDen[2,d_,i_] := 2(i+1)(i+3)(d-i+2) g[d,i];
  baseDen[3,d_,i_] := 2(i+4)(d-i+3) baseDen[2,d,i];
  baseNum[m_Integer,d_,i_] := With[{j=d-i},
    Binomial[m,2] (d+m+2)(j-2) (
      (j+m)(d-2i-1)(d-2i-2) f[m,i+1,j-1] -
      (j-1)(i+1)(i+m+1) f[m,i,j]) - baseDen[m,d,i]];
  baseB[m_Integer,d_,i_] := 1 + baseNum[m,d,i]/baseDen[m,d,i];

  (* Divide by lambda_max delta using the common denominator of u.
     The first summand in parentheses comes from index i+1. *)
  baseRatio[m_Integer,d_,i_] := With[{j=d-i},
    m (d+m+2) rise[j-2,4]/(4 rise[i+3,m-2] rise[j,m+1] g[d,i]) (
      (d-2i-1)(d-2i-2)(j+m) scaled[m,i+1,j-1]/((i+1)(i+m+1)(j-1)) -
      scaled[m,i,j])];
  check["3.1-2: common denominators and normalized differences",
    And @@ Table[zeroQ[scaled[m,i,j]-f[m,i,j]] &&
      zeroQ[baseRatio[m,d,i]-baseB[m,d,i]],{m,2,3}]];

  p2 = baseNum[2,3x+y+7,x+1];
  q2 = -baseNum[2,2x+3y+4,x+y+1];
  p3 = baseNum[3,3x+y+6,x+1];
  q3 = -baseNum[3,2x+3y+4,x+y+1];
  check["3.1-2: four shifted base polynomials",
    AllTrue[{p2,q2,p3,q3},positive[#,{x,y}] &] &&
    ({p2,q2,p3,q3}/.{x->0,y->0}) === {5440,176,15840,8640} &&
    (Exponent[#,y]& /@ {p2,q2,p3,q3}) === {6,6,7,8} &&
    zeroQ[Coefficient[p2,y,6]-(x+2)] &&
    zeroQ[(p2/.y->0)-4(x+2)(x+4)(2x^4+23x^3+102x^2+209x+170)]];
  check["3.1-2: negative values on the critical line",
    zeroQ[baseB[2,3i+2,i]+(2i^3+4i^2+3i+3)/((i+1)(i+3))] &&
    zeroQ[baseB[3,3i+2,i]+(3i+7)(2i^4+5i^3+4i^2-2i+6)/
      ((i+1)(i+3)(i+4)(2i+5))] &&
    positive[2i^4+5i^3+4i^2-2i+6/.i->x+1,{x}]];
  edge = baseB[2,d,(d-3)/3];
  edgeDen = (d+6)(2d+9)(8d^2+3d-9);
  check["3.1: corank two on d = 3 i + 3",
    zeroQ[edge edgeDen - 3(d+4)(d+9)(2d-3)(2d+3)] &&
    zeroQ[(1-edge) edgeDen - 2(d+3)(2d^3+3d^2+27d+81)] &&
    positive[edgeDen/.d->x+6,{x}]];

  (* Lemmas 3.3 and 3.4. Recover the numerator of Qm+Rm-1
     from the recurrence coefficients in Section 2. *)
  ell[m_,d_,i_] := d^2-3d i-d+3i^2+i m+2i;
  hh[m_,d_,i_] := m(i+2)(d-i-2)(d-i+1)(m+d+2) ell[m,d,i]/
    (4(i+m)(i+m+1) g[d,i]);
  km[m_,d_,i_] := i(i+2)(d-i-2)(d-i-1)(d-i+1)(m+d+1)(m+d+2)/
    (4(i+m)(i+m+1) g[d,i]);
  qm[m_,d_,i_] := (m+1)(m+d+3)/((m+d+1)(m+d-i+1));
  rm[m_,d_,i_] := hh[m+1,d,i]-qm[m,d,i](hh[m,d,i]+km[m,d,i]);
  kernel[m_,d_,i_] := With[{n=m+d},
    (n+1)(n-i+1)(i+m) ell[m+1,d,i] -
    (n+2)(i+m+2)(m ell[m,d,i]+i(d-i-1)(n+1))];
  num[m_,d_,i_] := With[{n=m+d},
    (i+2)(m+1)(d-i-2)(d-i+1)(n+3) kernel[m,d,i] +
    4(i+m)(i+m+1)(i+m+2) g[d,i] ((m+1)(n+3)-(n+1)(n-i+1))];
  den = 4(i+m)(i+m+1)(i+m+2)(m+d+1)(m+d-i+1) g[d,i];
  check["3.3: corank recurrence and cancellation of cubic and quartic terms",
    zeroQ[den (qm[m,d,i]+rm[m,d,i]-1)-num[m,d,i]] &&
    With[{j=d-i,e=m+i},zeroQ[kernel[m,d,i] -
      (j(j-1)(j-2i-2)+2i(i+1))e(e+2) -
      (j-1)(j(j-i-1)^2 e-i(i+1)(j+2)(e+2))]] &&
    Exponent[Expand[num[m,d,i]],m] <= 4];
  plus = num[x+3,3y+9+w,y+2];
  minus = -num[x+3,2y+3w+9,y+w+3];
  check["3.3: all coefficients of N+ and N-",
    positive[plus,{x,y,w}] && positive[minus,{x,y,w}] &&
    ({plus,minus}/.{x->0,y->0,w->0}) === {7990080,13440000}];
  crit = {
    4(i+2)^2(2i+3)(10i^3+35i^2+13i-3),
    (i+2)(32i^5+420i^4+1396i^3+1519i^2+301i-78),
    48i^5+432i^4+1204i^3+1154i^2+159i-54,
    (i+2)(18i^3+71i^2+8i-3), i^2(2i+7)};
  critDen = 3(2i+x+3)(2i+x+4)(2i+x+5)(3i+x+6)(4i+x+6);
  check["3.3: critical line m = i + 3 + x",
    zeroQ[critDen (qm[i+3+x,3i+2,i]+rm[i+3+x,3i+2,i]-1) -
      crit . Table[x^r,{r,0,4}]] &&
    AllTrue[crit/.i->y+1,positive[#,{y}] &]];

  (* Lemma 3.5. The fixed-rank formula has just three terms
     and one term at the two indices of the example. *)
  u7[i_Integer] := rise[m+8-i,i]/(i! (i+m)(i-1)!) Total[
    Table[rise[m,h-i+1]/((h-i)(h-i+1)(h-2i)!),{h,2i,6}]];
  b7 = (u7[3]-u7[2])/((2 rise[m+1,7]/(7! (m+9))) *
    (2 7! g[7,2]/(2! 4! 2! 3 4 5 6)));
  check["3.5: rank seven example",
    zeroQ[b7 - m(m+8)(m+9)(2m+13)/(3(m+2)(m+3)(m+4)(m+5))] &&
    Limit[b7,m->Infinity] === 2/3];

  (* Recover both polynomials from the two branches of theta. *)
  thetaMinus[m_] := (m+3i+3)/(2(3i+2));
  thetaPlus[m_] := (m+3i+3)/(2(m+1));
  lambdaDen = 2(i+m)(i+m+1)(i+m+2)(2i+m+2)(3i+m+2)(8i^2+3i-2);
  phi = Cancel[Together[(3i+2) lambdaDen/(3i+m+4) (
    qm[m,3i+1,i] thetaMinus[m]+rm[m,3i+1,i]-thetaMinus[m+1])]];
  s = Cancel[Together[(m+2) lambdaDen/(3i+m+4) (
    qm[m,3i+1,i] thetaPlus[m]+rm[m,3i+1,i]-thetaPlus[m+1])]];
  coeffs = {Coefficient[phi,m,1],Coefficient[phi,m,2],-Coefficient[phi,m,4]} /. i->x+2;
  endpoints = {phi/.m->2,phi/.m->3i} /. i->x+2;
  check["3.5: Phi coefficients and its two endpoint values",
    Exponent[phi,m] === 4 && Exponent[s,m] === 4 &&
    AllTrue[Join[coeffs,endpoints],positive[#,{x}] &] &&
    AllTrue[coeffs-{
      (x+3)(108x^6+1622x^5+10014x^4+32493x^3+58310x^2+54690x+20856),
      72x^6+972x^5+5304x^4+14851x^3+22188x^2+16331x+4356,
      16x^3+102x^2+212x+144},zeroQ] &&
    AllTrue[endpoints-{
      (x+4)(276x^6+4220x^5+26093x^4+83218x^3+143779x^2+126870x+44280),
      4(x+2)(2x+5)(3x+7)(54x^5+473x^4+1574x^3+2415x^2+1566x+216)},zeroQ]];
  check["3.5: derivative of Phi'(m)/m^2 is negative",
    zeroQ[D[D[phi,m]/m^2,m] + 2 Coefficient[phi,m,1]/m^3 +
      2 Coefficient[phi,m,2]/m^2 - 4 Coefficient[phi,m,4]]];
  gamma = 2i(i+1)(i+2);
  sigma = 8i^2+3i-2;
  nn = m+3i+1;
  check["3.5: factor comparisons for S",
    zeroQ[g[3i+1,i]+i sigma] && zeroQ[kernel[m,3i+1,i]+2i^2(nn+1)(nn+2)] &&
    zeroQ[s - gamma(2i-1)(m+1)(m+2)(nn+1)(nn+2) +
      sigma(m+i)(m+i+1)(m+i+2)((2i-1)(nn+2)+i+1)] &&
    zeroQ[3gamma-4sigma-2(i-2)(i-1)(3i+2)] &&
    zeroQ[gamma(m+2)-sigma(m+i+1)-gamma(m-3i+5)/4-(3gamma-4sigma)(m+i+1)/4] &&
    zeroQ[(m+1)nn-(m+i)(m+i+2)-i(m-i+1)-1] &&
    zeroQ[(2i-1)(nn+3)-((2i-1)(nn+2)+i+1)-(i-2)]];
  check["3.5: all coefficients of S at i=x+2 and m=3x+7+y",
    positive[s/.{i->x+2,m->3x+7+y},{x,y}] &&
    (s/.{i->2,m->7}) === 670680];

  (* Proposition 3.6. bin denotes Binomial[m+d,m]. In the recurrence
     for i=1 use Binomial[m+d-1,m+2]/bin = d(d-1)(d-2)/((m+d)(m+1)(m+2)). *)
  eta = d^3-6d^2+5d+3;
  du = -(m+d+1)(d bin/(m+1)-(m+d))/2 +
    m ell[m,d,1](m+d)/(2(d-2)(d-1)) bin d(d-1)(d-2)/((m+d)(m+1)(m+2));
  ratio = 3 du/eta;
  nu = d^3 m-4d^3-3d^2 m+18d^2-4d m-26d-6m-12;
  check["3.6: normalized difference at i = 1",
    zeroQ[d(d-2)(d-4)/3-(d-1)-eta/3] && positive[eta/.d->x+6,{x}] &&
    zeroQ[ratio - 3(m+d)(m+d+1)/(2eta) -
      3d ((d^2-5d+2)m-2(d+1)) bin/(2eta(m+1)(m+2))] &&
    zeroQ[2eta(m+1)(m+2)(Coefficient[ratio,bin]-1/(m+1))-nu]];
  check["3.6: two ranges for the coefficient of the binomial",
    positive[nu/.{m->x+5,d->y+6},{x,y}] &&
    positive[nu/.{m->4,d->x+8},{x}]];
  small[m0_,d0_] := With[{c=Binomial[m0+d0,m0]},
    {du,eta/3,du-(eta/3) Floor[c/(d0+1)]} /. {m->m0,d->d0,bin->c}];
  check["3.6: the three remaining pairs",
    {small[2,6],small[4,6],small[4,7]} === {{50,11,6},{433,11,103},{1914,29,725}}];

  (* Lemma 3.7 and Theorem 3.8. *)
  first = d (d+1)(d+2)/6-(d+2)-(d+2)(d-1)/2;
  check["3.7: lower bounds for the linear coefficient",
    zeroQ[first - (d+2)(d-3)(d+1)/6] &&
    nonnegative[Expand[6(first-14)]/.d->x+5,{x}] &&
    nonnegative[((n-1)(n-2)-42)/.n->x+8,{x}]];
  cubic = 8d^3+66d^2-315d-513;
  check["3.8: corank two and d = 3 i + 3 >= 9",
    zeroQ[(d+1)(d+2) edge/(d+4)-(d+2)/2-d(d+2)cubic/(2edgeDen)] &&
    zeroQ[(cubic/.d->x+9)-(8x^3+282x^2+2817x+7830)] &&
    positive[cubic/.d->x+9,{x}]];
];

True
