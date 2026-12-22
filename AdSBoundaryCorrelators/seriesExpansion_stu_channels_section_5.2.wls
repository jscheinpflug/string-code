#!/usr/bin/env wolframscript
(* ::Package:: *)

(* ::Title:: *)
(*This file produces coefficients needed for the s-, t-, and u-channel exchange diagrams defined in section 5.2 of the paper "AdS Boundary Correlators from String Field Theory" by Cho, Gomide, Pitombo, and Scheinpflug.*)
(**)
(*It first performs transformation to the reduced correlator and then series-expand the integrands in appropriate plumbing variables in s-, t-, and u-channels.*)
(**)
(*This code is produced by ChatGPT Astra 6.3 under the supervision of the authors.*)


(* ::Title:: *)
(* From four axions (5.15) to the reduced sphere (5.20) and its three plumbing expansions *)


(* Only built-in Wolfram Language functions are used. All arithmetic is exact.

   The first section derives iTilde, using the Ward identity and the
   integrated row relation in Appendix I.3.2. For the intermediate steps use
      reduction["RowCorrection"]        contribution from the leading calK
      reduction["WardCorrection"]       E^(-1) W[E F0]
      reduction["V1"]                   derived reduced correction (5.21).
   The three channel sections print every level 0 through 10. For example,
      seriesResults["t"][3]["D1"][2]      gives D_3^(1,2) at z = 1,
      seriesResults["u"][4]["Q"][6]       gives Q_(4,6) at infinity,
      levelData["s",12]["r"]              computes another level on demand.
   Each row stores D1, g, f by the power k of ell and P, Q by spin j.
   For example, Values[levelData["s",3]["f"]].ell^{0,1,2,3} reconstructs
   D_3^(1) - g_3. Level zero uses J0 and J1 instead, as in (5.28).
   Change lastLevel below to change the printed range. There is no level
   cutoff in the recurrences. The script writes no files.
*)

BeginPackage["SeriesExpand`"];
ClearAll["SeriesExpand`*", "SeriesExpand`Private`*"];
levelData::usage = "levelData[channel,n] gives exact coefficients for s, t or u at any nonnegative level.";
seriesResults::usage = "seriesResults[channel][n] is the printed result for that channel and level.";
reduction::usage = "Steps from (5.15) to (5.21), with the common sphere measure and Koba-Nielsen factor stripped.";
iTilde::usage = "Density in (5.21) relative to d^2 z/Pi, through eps = 1/R^2.";
sv::usage = "sv[{i,...}] denotes the single-valued function L_(i,...) of z and zb in Appendix F.";
aS::usage = "aS = a_s = S-hat_12.";
aT::usage = "aT = a_t = S-hat_23.";
aU::usage = "aU = a_u = -aS-aT. In the u chart (aU,aT) are coordinates.";
z::usage = "Worldsheet cross ratio.";
zb::usage = "Conjugate of z, treated as independent for coefficient extraction.";
eps::usage = "Expansion parameter 1/R^2.";
ell::usage = "Radial variable -log|lambda|^2.";
cutT::usage = "Lower bound T = -4 log r of the radial integral.";
Begin["`Private`"];

lastLevel = 10;

check[test_,where_] := If[!TrueQ[test],
  Print["FAILED  ",where]; If[$FrontEnd === Null, Exit[1], Abort[]]];
zeroQ[expr_] := TrueQ[Cancel[Together[expr]] === 0];
show[label_,expr_] := If[$FrontEnd === Null,
  Print[label," = ",ToString[expr,InputForm,PageWidth->Infinity]],
  Print[Row[{Style[label,Bold]," = ",expr}]]];



(* ::Section:: *)
(* 1. From the axion integrand to H(u,v), before cutting the sphere *)


(* ::Subsection:: *)
(* 1a. The input in (5.15)-(5.16) and Table 1 *)


(* Write Dbulk[F] for the integral (5.30) over Y and the four t_i.
   We want u^2 H/(P12 P34)^4, with u=P12 P34/(P13 P24) and
   v=P14 P23/(P13 P24). Only the sphere density and overall prefactor
   change in the reduction. Dbulk and the four external legs stay fixed.
   Write the sphere measure as d^2 z/(Pi |z|^2) times
     E = |z|^(-2 aS) |1-z|^(-2 aT) = exp(-aS L_0 - aT L_1).
   Work at fixed hatted invariants through eps=R^(-2). In this measure
   the prefactor in (5.15) becomes 2 gs^2/(9 R^11). In (I.47) it is
   4 gs^2/(9 R^11), so we divide the whole axion bracket by two.
   In particular calK below is the six-variable factor of (5.16).
   It must be reduced before identifying the two-variable K of (I.48). *)
axionPref = 2 gs^2/(9 Pi radius^11);
normI = 4 gs^2/(9 radius^11);
toI = Cancel[Pi axionPref/normI];

(* x13, x14, x24, x34 are the other four S-hat_ij. *)
calK = (aS x34 (aS^2+3 aS aT+3 aT^2)
      + x14 aT (aT^2+3 aS aT+3 aS^2)
      + x13 x24 (aS^2-aS aT+aT^2))/aT^2;
weight3 = (aS^2 sv[{0,0,0}] + aS (x13+aT) sv[{0,0,1}]
         + aS x13 sv[{0,1,0}] + aT (aS+x13) sv[{0,1,1}]
         + x13 aT sv[{1,0,1}] + aT^2 sv[{1,1,1}]
         + (aS^2+(x13+aT)^2) Zeta[3]);

(* Table 1 in descending powers of aS. E.g. hom[{p,q,r}] =
   p aS^2 + q aS aT + r aT^2. The empty word is 1. *)
hom[v_] := Sum[v[[j+1]] aS^(Length[v]-1-j) aT^j,{j,0,Length[v]-1}];
table1 = (-hom[{56,108,45,-15,-4}]/(2 aT^3)
          + hom[{20,61,35,3,-6,-10}] sv[{0}]/(2 aT^3)
          - hom[{26,54,85,57,3}] sv[{1}]/(2 aT^2)
          - hom[{2,11,11,13,10,4,0}] sv[{0,0}]/aT^3
          + 2 hom[{5,13,26,25,12,4}] sv[{0,1}]/aT^2
          + 3 aT hom[{1,1,-1}] sv[{1,1}]);
axionBracket = calK + eps (calK weight3 + table1);

(* The measure and E are invariant under z <-> zb. Under the integral
   we can replace the Table 1 word 01 by its reflection average
   (L_01+L_10)/2 = L_0 L_1/2. Their difference from L_01 is odd
   under reflection and integrates to zero on each of the three charts.
   The two repeated-letter identities hold pointwise, by (F.2),(F.5). *)
logBasis = {sv[{0,1}]->sv[{0}] sv[{1}]/2,
            sv[{0,0}]->sv[{0}]^2/2, sv[{1,1}]->sv[{1}]^2/2};
v0 = toI Coefficient[axionBracket,eps,0];
vExplicit = toI (Coefficient[axionBracket,eps,1] /. logBasis);



(* ::Subsection:: *)
(* 1b. Eliminate the four row sums, including their order-eps contribution *)


(* delta_i = Sum_{j!=i} S-hat_ij. Solve for the four dependent entries
   at fixed aS and aT. A bar means evaluation at delta = 0. *)
edge = {{0,aS,x13,x14},{aS,0,aT,x24},{x13,aT,0,x34},{x14,x24,x34,0}};
rows = Total /@ edge;
deltas = {d1,d2,d3,d4};
solveRows = First@Solve[Thread[rows==deltas],{x13,x14,x24,x34}];
atZero = Thread[deltas->0];
bar = solveRows /. atZero;

(* Appendix I.3.2 uses an identity under Dbulk, delta_i f ~ eps R_i[f].
   Here and below this is the formal integrand prescription in (I.49),
   first on regular insertions, then on meromorphic coefficients with
   the massless poles treated separately. It assumes the IBP conditions
   of the draft. No real-contour convergence at finite R is inferred.

   Implement E^(-1) partial_x(E f) by dx[x,f]. This derivative acts on
   every factor to its right, including any aT denominator. fourD[i,f]
   is E^(-1)(4+D_i)(E f). The 4 comes from dt_i t_i^3 in (5.20). *)
dx[x_,f_] := D[f,x] - Switch[x,aS,sv[{0}],aT,sv[{1}],_,0] f;
euler[i_,f_] := Total[(# dx[#,f])& /@ DeleteCases[edge[[i]],0]];
fourD[i_,f_] := 4 f + euler[i,f];

(* In (I.49) the pairs containing i sum to (4+D_i) D_i and cancel
   the last term. For the remaining pairs k,l, D_k commutes with
   S-hat_il and D_l with S-hat_ik. Apply the bar only AFTER differentiating. *)
rowOp[i_,f_] := Total[Map[Function[kl,With[{k=First[kl],l=Last[kl]},
  With[{df=dx[edge[[k,l]],f]},
    edge[[i,l]] fourD[k,df] + edge[[i,k]] fourD[l,df]]]],
  Subsets[DeleteCases[Range[4],i],{2}]]]/2;

(* v0 is quadratic in the rows. Write v0 = bar(v0) + Sum delta_i U_i,
   U_i = v0_,i(0) + Sum delta_j v0_,ij(0)/2. Reinsert the actual row
   sums inside U_i. The derivatives in R_i can remove a delta_j, so
   discarding the quadratic terms in advance would change the answer. *)
vRows = v0 /. solveRows;
uRows = Table[(D[vRows,deltas[[i]]] /. atZero) +
   Sum[rows[[j]] (D[vRows,deltas[[i]],deltas[[j]]] /. atZero)/2,{j,4}],{i,4}];
i0 = Factor[v0 /. bar];
check[zeroQ[v0-i0-rows . uRows],"exact decomposition of calK/2"];
rowCorrection = Together[Total[Table[rowOp[i,uRows[[i]]],{i,4}]] /. bar];
(* The explicit first-order term already carries eps, so use only its bar. *)
i1Explicit = vExplicit /. bar;
i1 = i1Explicit + rowCorrection;



(* ::Subsection:: *)
(* 1c. Invert the superconformal Ward identity (I.36), (I.48)-(I.50), (I.58) *)


(* The component relation is the physical input in addition to (5.15).
   Use its integrand form (I.48) on the uncut sphere:
     I0 = K F0,    I1 = K F1 + E^(-1) W[E F0].
   I0,I1 and F0,F1 here are stripped of E. The two first-derivative
   coefficients are interchanged under aS <-> aT. The mixed derivative
   and the zeroth-order term each occur only once. *)
kin = (aS^2+aS aT+aT^2)^2;
firstW[x_,y_] := -4 x^4+13 x^3 y+21 x^2 y^2+16 x y^3+8 y^4;
ward[f_] := (-aS^5 dx[aS,dx[aS,f]] - aT^5 dx[aT,dx[aT,f]]
    + firstW[aS,aT] dx[aS,f] + firstW[aT,aS] dx[aT,f]
    + (aS+aT) hom[{2,3,7,3,2}] dx[aS,dx[aT,f]] + 27 aS aT (aS+aT) f);
f0 = Cancel[i0/kin];
wardCorrection = Together[ward[f0]];
f1 = Together[(i1-wardCorrection)/kin];
check[zeroQ[i0-kin f0] && zeroQ[i1-kin f1-wardCorrection],"forward Ward map"];

(* The weight-three piece simply inherits the factor calK. All other
   terms are (Table 1 / 2 + rowCorrection - wardCorrection) / I0.
   Collect by word to exhibit the cancellation of L_1 and L_1^2.
   Return L_0^2 to 2 L_00 for comparison with (5.21). *)
ratio = Expand[Together[f1/f0]];
lowPart = ratio /. {sv[{_,_,_}]->0,Zeta[3]->0};
vHigh = Collect[Expand[ratio-lowPart],sv[{_,_,_}],Factor];
check[zeroQ[vHigh-(weight3 /. bar)],"weight three"];
vLow = Collect[lowPart /. sv[{0}]^2->2 sv[{0,0}],
               {sv[{0,0}],sv[{0}],sv[{1}]},Factor];
v1 = vHigh + vLow;
check[zeroQ[(vLow /. logBasis) i0 -
   (toI (table1 /. logBasis)+rowCorrection-wardCorrection)],"lower weights"];
(* Compare with the draft only after the reduction. *)
check[zeroQ[f0-1/aT^2] && zeroQ[vLow-(
   -1/aT+(2 aS+aT)/aT sv[{0}]-aS (aS+2 aT)/aT sv[{0,0}]
   +(2 aS+aT)/2 sv[{0}] sv[{1}])],"reduced density (5.21)"];

(* The four D operators in (I.36) supply R^8 at leading order. With
   the crossing sum normalized as in (I.48), the axion prefactor is
   4 Pi^2 gs^2/9 times the reduced one. Restore the common measure.
   In particular u^2 H/(P12 P34)^4 = normH Dbulk[Integral d^2 z/Pi iTilde].
   hol[z] hol[zb] = E/|z|^2, with conjugate branches paired. *)
normH = Cancel[normI/(4 Pi^2 gs^2/9)];
hol[w_] := w^(-1-aS) (1-w)^(-aT);
iTilde = hol[z] hol[zb] f0 (1 + eps v1);
reduction = <|"AxionBracket"->axionBracket,"Rows"->solveRows,"I0"->i0,
  "ExplicitI1"->i1Explicit,"RowCorrection"->rowCorrection,"I1"->i1,
  "K"->kin,"WardCorrection"->wardCorrection,"F0"->f0,"F1"->f1,
  "Weight3"->vHigh,"LowerWeights"->vLow,"V1"->v1,"Prefactor"->normH|>;

Print["========== (5.15) -> (5.20)-(5.21) =========="];
Print["Strip d^2z/(Pi |z|^2) and E = exp(-aS L_0 - aT L_1)."];
show["(5.15) -> (I.47) bracket multiplier",toI];
show["(5.16) calK",calK];
show["(I.49) dependent invariants as functions of row sums",solveRows];
show["I0 = bar(calK/2)",i0];
Print["I1 = I0 times the reduced weight-three terms + (Table 1)/2 + row correction."];
show["Weight three",vHigh];
show["(Table 1)/2, reflection averaged",toI (table1 /. logBasis)];
show["I1, correction from reducing calK/2",rowCorrection];
show["(I.48) K",kin];
show["(I.58) F0 = I0/K",f0];
show["(I.50) W[E F0]/E",wardCorrection];
show["(I.58) F1/F0, weight <= 2",vLow];
show["(5.21) V1 = F1/F0",v1];
Print["(5.20) u^2 H(u,v)/(P12 P34)^4 = prefactor Dbulk[Integral d^2z/Pi iTilde]"];
show["prefactor (radius = R)",normH];
show["iTilde",iTilde];

(* Multiply the leading density by the Jacobian in each chart. The
   correction multiplies this same density. Shuffle the sole product
   by (F.5) so its coefficient can be projected one word at a time. *)
leading = iTilde /. eps -> 0;
logDerivative = Simplify[D[leading,z]/leading];
correction = Expand[Cancel[Coefficient[iTilde,eps]/leading]];
linearV = correction /. sv[{0}] sv[{1}] -> sv[{0,1}] + sv[{1,0}];
(* Treat constant terms as multiples of the empty word L_empty = 1. *)
wordV = Expand[linearV + (sv[{}]-1) (linearV /. _sv -> 0)];

check[zeroQ[(wordV /. sv[{}]->1)-linearV] &&
  zeroQ[(wordV /. sv[w_]:>scale sv[w])-scale wordV],"shuffle linearity"];



(* ::Section:: *)
(* 2. Plumbing, the measure and the holomorphic series *)


(* Glue infinity on the left sphere to zero on the right using (D.1),
   (D.4). If xi = 1/(r zetaL) + 1/2, then r zetaR = lambda (xi-1/2).
   The right-sphere coordinate is eta[xi]. Map eta[0], 1, infinity
   to 0, 1, infinity. The other left puncture xi=1 maps to Z in (D.6). *)
eta[xi_] := lambda (xi-1/2)/(1 + lambda (xi-1/2)/2);
plumbZ = Factor[(eta[1]-eta[0])/(1-eta[0])];
check[zeroQ[plumbZ-lambda/(1+lambda/4)^2],"cubic sewing"];
zMap = <|"s" -> plumbZ, "t" -> 1-plumbZ, "u" -> 1/plumbZ|>;
pair = <|"s" -> {aS,aT}, "t" -> {aT,aS}, "u" -> {aU,aT}|>;
localRules = <|"s" -> {}, "t" -> {}, "u" -> {aS -> -aU-aT}|>;

(* For z = z_c(lambda), pull back d^2 z/|z|^2 to
   d^2 lambda/|lambda|^2 times |lambda z_c'/z_c|^2. Set
   lambda = r^2 q = exp(-ell/2 + i theta). Integrating inward gives
   d ell d theta/(2 Pi), ell >= T. The holomorphic density is now
     B = lambda z_c' hol[z_c] = (phase) lambda^(o-a) h(lambda)
   where {a,b}=pair[c], h(0)=1. Find o and h from lambda B'/B.
   At z=1 the Jacobian supplies an extra lambda, so o=1 there.
   The factor 1/aT^2 always stays outside |B|^2. *)
chart[c_] := chart[c] = Module[
  {w=zMap[c], a,b, rate,o,alpha,beta,jac},
  {a,b} = pair[c];
  jac = Factor[lambda D[w,lambda]/w];
  rate = Cancel[(1 + lambda D[w,{lambda,2}]/D[w,lambda] +
                 lambda D[w,lambda] (logDerivative /. z -> w)) /. localRules[c]];
  o = Expand[(rate /. lambda -> 0) + a];
  check[o === If[c === "t",1,0],{c,"first level"}];
  (* h = (1+lambda/4)^alpha (1-lambda/4)^beta. Read the two
     exponents from the residues of B'/B at -4 and 4. *)
  alpha = Expand[Cancel[(lambda+4) rate/lambda] /. lambda->-4];
  beta = Expand[Cancel[(lambda-4) rate/lambda] /. lambda->4];
  check[zeroQ[rate-(o-a)-lambda (alpha/(4+lambda)-beta/(4-lambda))],
        {c,"Koba-Nielsen powers and Jacobian"}];
  <|"jac"->jac, "o"->o, "alpha"->alpha, "beta"->beta|>
];

(* In all three charts alpha=2(a+b)-1 and beta=1-2(b+o).
   [lambda^m] h follows from (16-lambda^2) h' =
   (4(alpha-beta)-(alpha+beta)lambda) h. *)
h[_,m_Integer?Negative] := 0;
h[_,0] := 1;
h[c_,m_Integer?Positive] := h[c,m] = With[
  {alpha=chart[c]["alpha"], beta=chart[c]["beta"]},
  Expand[((alpha-beta) h[c,m-1]/4 + (m-2-alpha-beta) h[c,m-2]/16)/m]];



(* ::Section:: *)
(* 3. Pull back the single-valued functions through weight three *)


(* Use (F.1)-(F.2) in the actual chart. Write
   L_w(z_c) = Sum lambda^m lambdabar^n C[w,m,n](ell).
   At degree (0,0) only logs and the constant at the puncture survive.
   At 0 all nonempty words have zero constant. At 1 the convergent
   words 001 and 011 give -2 Li_3(1) and
   Integrate[Log[1-x]^2/x,{x,0,1}] = 2 Zeta[3], respectively.
   Shuffle with 0 or 1 fixes the four other mixed words. Single-valued
   weight-two constants vanish. For infinity use z=1/x, based at x=1:
   dz/z -> -dx/x, dz/(z-1) -> dx/(x-1)-dx/x. Thus the weight-three
   constant is the value at 1 minus the value at 1 of the transformed
   word (all lower-weight constants vanish). This leaves just 011,101,110. *)
atOne[{0,0,1}|{1,0,0}] = -2 Zeta[3];
atOne[{0,1,0}] = 4 Zeta[3];
atOne[{0,1,1}|{1,1,0}] = 2 Zeta[3];
atOne[{1,0,1}] = -4 Zeta[3];
atOne[_] = 0;
constant["s",_] = 0;
constant["t",w_] := atOne[w];
constant["u",w_] := If[Count[w,1] == 2,atOne[w],0];

(* A_i = lambda z_c'/(z_c-i). The constant of A_i determines the
   coefficient of -ell in L_i. Neither the phases nor log r appear
   here because lambda already includes r^2. *)
letter[c_,i_,k_] := letter[c,i,k] = SeriesCoefficient[
  Cancel[lambda D[zMap[c],lambda]/(zMap[c]-i)],{lambda,0,k}];
coef[_,{},m_,n_] := KroneckerDelta[m,0] KroneckerDelta[n,0];
coef[c_,w_List,0,0] /; w =!= {} := constant[c,w] +
   (-ell)^Length[w] (Times @@ (letter[c,#,0]& /@ w))/Length[w]!;

(* For m>0, (m-d/dell) C[w,m,n] = Sum_i A_first[i] C[tail,m-i,n].
   If m=0, n>0, differentiate the last letter with respect to lambdabar.
   The inverse on a polynomial F of degree <= d is the finite sum
   Sum F^(k)/m^(k+1). This also fixes all mixed powers m != n. *)
invertLog[f_,m_,d_] := Expand[Sum[D[f,{ell,k}]/m^(k+1),{k,0,d}]];
coef[c_,w_List,m_Integer?Positive,n_] /; w =!= {} :=
  coef[c,w,m,n] = invertLog[
    Sum[letter[c,First[w],i] coef[c,Rest[w],m-i,n],{i,0,m}],m,Length[w]];
coef[c_,w_List,0,n_Integer?Positive] /; w =!= {} :=
  coef[c,w,0,n] = invertLog[
    Sum[letter[c,Last[w],i] coef[c,Most[w],0,n-i],{i,0,n}],n,Length[w]];



(* ::Section:: *)
(* 4. The angular integral, (5.23)-(5.25) *)


(* The twist integral gives delta_ij exp(-i ell) for lambda^i lambdabar^j,
   where i and j are integer degrees. Thus m=n-o, and D_n^(0)=h_m^2/aT^2.
   The coefficient of |lambda|^(2n) in |lambda^o h|^2 L_w is the
   convolution below. Its radial exponential is exp[-(n-a) ell].
   The remaining polynomial has degree <= 3 in ell. *)
project[c_,w_,m_] := Sum[
  h[c,m-i] h[c,m-j] coef[c,w,i,j],{i,0,m},{j,0,m}];
diagonal[c_,n_] := Module[{m=n-chart[c]["o"],d0,d1},
  If[m<0,Return[{0,{0,0,0,0}}]];
  d0 = h[c,m]^2/aT^2;
  d1 = Together[((wordV /. localRules[c]) /. sv[w_] :> project[c,w,m])/aT^2];
  check[Exponent[d1,ell] <= 3,{c,n,"degree in ell"}];
  {d0, Table[Cancel[Coefficient[d1,ell,k]],{k,0,3}]}
];



(* ::Section:: *)
(* 5. Geometric subtraction and Laurent coefficients, (5.27)-(5.41) *)


(* For a polynomial vector v={v0,...,v3}, each ell^k integrates to
   (-d/dd)^k exp(-T d)/d with d=n-a. The finite [0,T] interval in
   (5.27) is regular. Taylor expanding v_k(n-d) therefore gives
   [d^(-j)] Sum_k k! v_k(n-d)/d^(k+1) for the full principal part.
   With v_k=f_(n,k), j=2 and 1 give (5.40) at a=n:
     q_n = f_1 - 2 f_2' + 3 f_3'',    r_n = f_0 - f_1' + f_2'' - f_3'''.
   Here primes mean d/da at fixed b. In geometry below p depends on b. *)
radial[v_,d_] := Exp[-cutT d] Sum[
  v[[k+1]] k! Sum[cutT^i/(i! d^(k+1-i)),{i,0,k}],{k,0,Length[v]-1}];
pole[v_,a_,n_,j_] := With[{terms = Table[
  (-1)^(k+1-j) k!/(k+1-j)! (D[v[[k+1]],{a,k+1-j}] /. a->n),
  {k,j-1,Length[v]-1}]}, Factor[Total[terms]]];

(* (5.36)-(5.38). Conjugate L-hat by exp(t a) inside the first
   variation of the heat operator. On p(b), d_a becomes t, giving
   -a^2 t^2 p/2 + (a^2 p'/2-2a p)t + 2(a+b)p' + b(a+b)p''/2.
   Integrating t from 0 to ell yields g in ascending powers of ell. *)
geometry[p_,a_,b_] := {0,
  2 (a+b) D[p,b] + b (a+b) D[p,{b,2}]/2,
  -a p + a^2 D[p,b]/4, -a^2 p/6};

(* (5.48)-(5.49). Set y=1+2 b/n. Since U_j has leading term (2y)^j,
   subtract each coefficient times U_j from highest degree down.
   Explicitly test the odd spins and reconstruct the original polynomial. *)
spinCoeffs[poly_,b_,n_] := Module[{rem,y,j,d=2 n-2,v},
  rem = Expand[poly /. b->n (y-1)/2];
  v = ConstantArray[0,d+1];
  Do[
    v[[j+1]] = Coefficient[rem,y,j]/2^j;
    rem = Expand[rem - v[[j+1]] ChebyshevU[j,y]],
    {j,d,0,-1}];
  check[rem === 0 && AllTrue[Range[1,d,2],v[[#+1]]===0&],
        {n,"spin range and parity"}];
  AssociationThread[Range[0,d,2],v[[1;;-1;;2]]]
];

(* Level zero has no massive heat-kernel subtraction or spin basis.
   The unshifted D1 polynomial gives the radial integral directly.
   Its Laurent coefficients in 1/(0-a)^j all vanish, even though
   the integral has a nonzero regular term. Keep the factor exp(a T). *)
light[c_,a_,d0_,d1_] := Module[{j0,j1,expected,raw,na=Missing["Massless"]},
  j0 = If[d0===0,0,-d0 Exp[a cutT]/a];
  j1 = Factor[radial[d1,-a]];
  raw = Table[pole[d1,a,0,j],{j,1,4}];
  expected = If[c==="t",0,Exp[a cutT]/aT^2 (
    -2 a Zeta[3]+cutT/aT+(a+aT) cutT^2/(2 aT)+a cutT^3/6)];
  check[zeroQ[j1-expected] && raw==={0,0,0,0},
        {c,0,"massless integral (5.28)"}];
  <|"p"->(d0 /. a->0), "g"->na, "f"->na, "q"->na, "r"->na, "P"->na, "Q"->na,
    "J0"->j0, "J1"->j1, "rawPoles"->AssociationThread[Range[4],raw]|>
];

levelData[c:("s"|"t"|"u"),n_Integer?NonNegative] := levelData[c,n] = Module[
  {a,b,d0,d1,base,p,g,f,q,r,cubic,quartic,pp,qq},
  {a,b} = pair[c];
  {d0,d1} = diagonal[c,n];
  base = <|"D0"->d0,"D1"->AssociationThread[Range[0,3],d1]|>;
  If[n==0, Return[Join[base,light[c,a,d0,d1]]]];
  (* Only p is put on shell at this step. Keep a free in D1 and g.
     In particular the original aT denominators must be differentiated
     in the t channel. Dropping them early spoils (5.40). *)
  p = Factor[d0 /. a->n];
  check[zeroQ[p-(Product[b+i,{i,1,n-1}]/n!)^2],{c,n,"leading pole"}];
  g = geometry[p,a,b];
  f = Cancel /@ (d1-g);
  {r,q,cubic,quartic} = Table[pole[f,a,n,j],{j,1,4}];
  check[{cubic,quartic}==={0,0},{c,n,"cubic and quartic poles"}];
  check[PolynomialQ[r,b] && Exponent[r,b]<=2 n-2,{c,n,"simple residue degree"}];
  pp = spinCoeffs[p,b,n]; qq = spinCoeffs[q,b,n];
  Join[base,<|"p"->p,"g"->AssociationThread[Range[0,3],g],
              "f"->AssociationThread[Range[0,3],f],"q"->q,"r"->r,
              "P"->pp,"Q"->qq|>]
];



(* ::Section:: *)
(* 6. Display exact results. Each channel is calculated separately. *)


(* In a notebook, group a long polynomial by powers of the pole variable.
   On the command line print complete, copyable InputForm expressions. *)
showPolynomial[label_,expr_,a_] := If[$FrontEnd === Null || LeafCount[expr]<180,
  show[label,expr],
  With[{num=Numerator[Together[expr]],den=Denominator[Together[expr]]},
    Print[Style[label,Bold],"  (sum of the rows)"];
    Print[Column[Table[a^i Coefficient[num,a,i]/den,{i,0,Exponent[num,a]}]]]]];
showLevel[c_,n_] := Module[{row=levelData[c,n]},
  Print["\n",c," channel, n = ",n];
  showPolynomial["D^(0)",row["D0"],First[pair[c]]];
  Do[showPolynomial["D^(1,"<>ToString[k]<>")",row["D1"][k],First[pair[c]]],{k,0,3}];
  If[n==0,
    show["p_0 (leading residue)",row["p"]];
    show["J_0[D^(0)]",row["J0"]];
    show["J_0[D^(1)]",row["J1"]];
    show["J_0[D^(1)] poles (order -> coefficient)",row["rawPoles"]];
    Print["The massive subtraction f, q, r and spin data P, Q apply to n >= 1."],
    show["p",row["p"]];
    Do[showPolynomial["f_"<>ToString[k],row["f"][k],First[pair[c]]],{k,0,3}];
    show["q (double pole)",row["q"]]; show["r (simple pole)",row["r"]];
    show["P (j -> coefficient)",row["P"]]; show["Q (j -> coefficient)",row["Q"]]
  ];
  row
];
showChannel[c_,max_] := Module[{info=chart[c],a,b},
  {a,b} = pair[c];
  Print["\n========== ",c," channel =========="];
  show["{pole variable, spectator}",{a,b}];
  show["z(lambda)",Factor[zMap[c]]];
  show["lambda z'/z",info["jac"]];
  show["o",info["o"]];
  show["h(lambda)",(1+lambda/4)^info["alpha"] (1-lambda/4)^info["beta"]];
  Print["Leading density = |lambda|^(2(",info["o"],"-",a,")) |h(lambda)|^2 / aT^2"];
  Print["At level n, extract degree n-o in each copy of h times the insertion."];
  Association@Table[n->showLevel[c,n],{n,0,max}]
];

Print["(D.6)  lambda = r^2 q, ell = -log|lambda|^2, cutT = -4 log r"];
show["Z(lambda)",plumbZ];



(* ::Section:: *)
(* s channel. z -> 0, expand at fixed aT. *)


sData = showChannel["s",lastLevel];



(* ::Section:: *)
(* t channel. z -> 1, expand at fixed aS. There is no n=0 term. *)


tData = showChannel["t",lastLevel];



(* ::Section:: *)
(* u channel. z -> infinity, expand at fixed aT with aS = -aU-aT. *)


uData = showChannel["u",lastLevel];
seriesResults = <|"s"->sData, "t"->tData, "u"->uData|>;



(* ::Section:: *)
(* Combine level zero and check the massive poles under crossing. *)


Print["\n========== Level zero, (5.28) =========="];
lightSum = Total[Table[seriesResults[c][0]["J0"] +
                eps seriesResults[c][0]["J1"],{c,{"s","t","u"}}]];
sg = 1/(aS aT aU);
(* Subtract the two T=0 leading pieces, whose sum equals sg using
   aU=-aS-aT. The remainder is built from the computed radial integrals. *)
regular0 = Total[Table[With[{row=seriesResults[c][0]},
    row["J0"] - (row["J0"] /. cutT->0) + eps row["J1"]],{c,{"s","t","u"}}]];
check[zeroQ[(lightSum-sg-regular0) /. aU->-aS-aT],"combined (5.28)"];
show["Supergravity",sg];
show["Subtracted remainder through eps",regular0];

Do[
  Do[check[zeroQ[sData[n][key]-(tData[n][key] /. aS->aT)] &&
           zeroQ[sData[n][key]-uData[n][key]],{n,key,"crossing"}],
     {key,{"p","q","r"}}];
  Do[check[sData[n][key]===tData[n][key]===uData[n][key],{n,key,"crossing"}],
     {key,{"P","Q"}}],{n,1,lastLevel}];
If[lastLevel>=1,check[zeroQ[sData[1]["r"]-(2 Zeta[3]-1)] &&
  sData[1]["q"]===-1,"first massive pole (5.45)"]];
Print["All checks passed for s, t, u at levels 0 through ",lastLevel,"."];

End[];
EndPackage[];
