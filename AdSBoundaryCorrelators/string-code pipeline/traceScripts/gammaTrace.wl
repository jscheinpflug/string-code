(* ::Package:: *)
(* gammaTrace.wl -- evaluate every gamma-matrix structure of a StringCode correlator with the explicit 16x16 matrices.

   Usage (in a kernel where the correlator lives, StringCode loaded or not):
     Get["/Users/joaogomide/Documents/Notebooks/AdSVirasoroShapiro/string-code pipeline/traceScripts/gammaTrace.wl"];
     traced = TraceCorrelator[corr];

   Conventions (as in the scripts of 2026-11-24/25):
     * GammaAntisymmetricProductHold[links,a,b] -> StringCode's own matrix (Private`gammaProductFactorMatrixRaw), bare {} -> delta / CUD / CDU by chirality;
     * bispinor profiles (A_i, F1, F2) are chiral-chiral, X_sc = Dup^T.X_draft.Dup with A_i(draft) = k_i.L and F(draft) = -L^10 U^1 L^2 U^3 L^4;
     * derivatives on A_i -> k_i; axion momenta null and in AdS5 (labels 10,1,2,3,4);
     * k_i.k_j -> Mandelstams: k1.k2 = k3.k4 -> s, k1.k3 = k2.k4 -> t, k1.k4 = k2.k3 -> -s-t;
     * an H or Hc profile stays symbolic: its slots become k[i] (momentum contracted in) or repeated dummies \[Rho], \[Sigma] (index contractions);
     * explicit vectors: k1[mu]..k4[mu] = k_i (same as a derivative on A_i); q[mu] stays symbolic like H, its slot filled the same way
       (q[k[i]] = q.k_i, q[\[Rho]] H[\[Rho],..], q[\[Rho]] q[\[Rho]] = q^2);
     * \[Delta][a,b] -> 10d delta (trace 10), PA/PS[a,b] -> AdS5/S5 projectors (trace 5).
   Input: a sum of products (as exported). Output: Sum over distinct traced values p(s,t,H) * (sum of the original scalar coefficients). *)

BeginPackage["GammaTrace`"];
TraceCorrelator::usage = "TraceCorrelator[expr] evaluates all gamma-matrix traces of the correlator expr; options \"Configurations\" (16), \"FitConfigurations\" (12), \"Verbose\" (True), \"Invariants\" (\"S\": k_i.k_j -> -S[i, j] with S[i, j] = dot[der[Ai], der[Aj]], the six i < j independent, no momentum conservation; \"Mandelstam\": the old s, t rules with conservation; \"dot\": dot[ki, kj]). The old option \"Mandelstam\" -> True/False still selects \"Mandelstam\"/\"dot\".";
Begin["`Private`"];

$dir = DirectoryName[$InputFileName];
mats = Import[FileNameJoin[{$dir, "matsData.wxf"}]];
LLn = N[mats["L"]]; Dn = N[mats["Dup"]]; Fsc = Transpose[Dn] . N[mats["F"]] . Dn;
chainN = Association[KeyValueMap[#1 -> N[Normal[#2]] &, mats["chainTab"]]];
CUDn = N[mats["CUD"]]; CDUn = N[mats["CDU"]]; Id16 = IdentityMatrix[16]; Id10 = N[IdentityMatrix[10]];
PAn = N[DiagonalMatrix[Table[If[MemberQ[{10, 1, 2, 3, 4}, m], 1, 0], {m, 10}]]]; PSn = Id10 - PAn;
xsc[v_] := Transpose[Dn] . (v . LLn) . Dn;

fac[x_] := If[Head[x] === Times, List @@ x, {x}];
sumTerms[x_] := If[Head[x] === Plus, List @@ x, {x}];
nm[x_Symbol] := SymbolName[x]; nm[x_] := ToString[x, InputForm];
headName[f_] := If[AtomQ[Head[f]], If[Head[Head[f]] === Symbol, SymbolName[Head[f]], "?"], If[AtomQ[Head[Head[f]]] && Head[Head[Head[f]]] === Symbol, SymbolName[Head[Head[f]]], "?"]];
vecHeads = {"k1", "k2", "k3", "k4", "q"};
tensorHeads = Join[{"GammaAntisymmetricProductHold", "R", "F1", "F2", "Hc", "\[Delta]", "PA", "PS", "der"}, vecHeads];
vecQ[x_] := !AtomQ[x] && Length[x] == 1 && MemberQ[vecHeads, headName[x]];
tensQ[x_] := (MemberQ[tensorHeads, headName[x]] && (!MemberQ[vecHeads, headName[x]] || vecQ[x])) || (Head[x] === Power && tensQ[x[[1]]]);
linkSig[l_] := If[AtomQ[l], SymbolName[l] /. {"CUDHold" -> "CUD", "CDUHold" -> "CDU"}, SymbolName[Head[l]] /. {"GammaDUHold" -> "DU", "GammaUDHold" -> "UD"}];

neutral[k_] := Module[{ch = {}, bi = {}, df = {}, H = None, dl = {}, pr = {}, qs = {}, fs},
   fs = Flatten[If[Head[#] === Power && IntegerQ[#[[2]]] && #[[2]] > 0, ConstantArray[#[[1]], #[[2]]], {#}] & /@ fac[k], 1];
   Do[Switch[headName[f],
      "k1" | "k2" | "k3" | "k4", AppendTo[df, {"A" <> StringDrop[headName[f], 1], nm[f[[1]]]}],
      "q", AppendTo[qs, nm[f[[1]]]],
      "GammaAntisymmetricProductHold", AppendTo[ch, {linkSig /@ f[[1]], nm /@ Cases[f[[1]], _[x_] :> x], nm[f[[2]]], nm[f[[3]]]}],
      "R", Do[With[{x = p[[1]], kn = SymbolName[Head[p[[1]]]]},
          If[kn === "H", H = {"H", Join[nm /@ List @@ x, nm /@ p[[2]]]}, AppendTo[bi, {kn, nm[x[[1]]], nm[x[[2]]], nm /@ p[[2]]}]]], {p, List @@ f}],
      "F1" | "F2", AppendTo[bi, {"F", nm[f[[1]]], nm[f[[2]]], {}}],
      "Hc", H = {"Hc", nm /@ List @@ f},
      "der", AppendTo[df, {SymbolName[Head[f[[0, 1]]]], nm[f[[1]]]}],
      "\[Delta]", AppendTo[dl, {nm[f[[1]]], nm[f[[2]]]}],
      "PA" | "PS", AppendTo[pr, {SymbolName[Head[f]], nm[f[[1]]], nm[f[[2]]]}],
      _, Print["TraceCorrelator: unknown tensor factor ", f]; Abort[]], {f, fs}];
   (* symbolic object = H (slot group 1, its derivatives group 2) times the q vectors (group 3) *)
   H = Which[H === None && qs === {}, None,
     H === None, {"none", qs, ConstantArray[3, Length[qs]]},
     True, {H[[1]], Join[H[[2]], qs], Join[{1, 1}, ConstantArray[2, Length[H[[2]]] - 2], ConstantArray[3, Length[qs]]]}];
   <|"chains" -> ch, "bis" -> bi, "derf" -> df, "H" -> H, "deltas" -> dl, "proj" -> pr|>];

rowChi = <|"CUD" -> "c", "CDU" -> "a", "DU" -> "a", "UD" -> "c"|>; colChi = <|"CUD" -> "a", "CDU" -> "c", "DU" -> "c", "UD" -> "a"|>;
network[nk_, tv_] := Module[{chi = <||>, ts = {}, set, bare, open = {}, H = nk["H"], slots, ren = <||>},
   set[i_, c_] := If[KeyExistsQ[chi, i] && chi[i] =!= c, Print["chirality clash at ", i]; Abort[], chi[i] = c];
   Do[set[b[[2]], "c"]; set[b[[3]], "c"], {b, nk["bis"]}];
   Do[If[c[[1]] =!= {}, set[c[[3]], rowChi[c[[1, 1]]]]; set[c[[4]], colChi[c[[1, -1]]]]], {c, nk["chains"]}];
   bare = Select[nk["chains"], #[[1]] === {} &];
   Do[Do[Which[KeyExistsQ[chi, c[[3]]] && !KeyExistsQ[chi, c[[4]]], chi[c[[4]]] = chi[c[[3]]], !KeyExistsQ[chi, c[[3]]] && KeyExistsQ[chi, c[[4]]], chi[c[[3]]] = chi[c[[4]]]], {c, bare}], {3}];
   Do[If[c[[1]] === {},
       If[!KeyExistsQ[chi, c[[3]]] || !KeyExistsQ[chi, c[[4]]], Print["undetermined chirality ", c]; Abort[]];
       AppendTo[ts, {Switch[{chi[c[[3]]], chi[c[[4]]]}, {"c", "a"}, CUDn, {"a", "c"}, CDUn, _, Id16], {c[[3]], c[[4]]}}],
       If[!DuplicateFreeQ[c[[2]]], Return[0, Module]];
       AppendTo[ts, {chainN[c[[1]]], Join[c[[2]], {c[[3]], c[[4]]}]}]], {c, nk["chains"]}];
   Do[If[b[[1]] === "F", AppendTo[ts, {Fsc, {b[[2]], b[[3]]}}],
       AppendTo[ts, {xsc[tv[b[[1]]]], {b[[2]], b[[3]]}}]; Do[AppendTo[ts, {tv[b[[1]]], {d}}], {d, b[[4]]}]], {b, nk["bis"]}];
   Do[AppendTo[ts, {tv[d[[1]]], {d[[2]]}}], {d, nk["derf"]}];
   Do[If[d[[1]] === d[[2]], AppendTo[ts, {10., {}}], AppendTo[ts, {Id10, d}]], {d, nk["deltas"]}];
   Do[With[{P = If[d[[1]] === "PA", PAn, PSn]}, If[d[[2]] === d[[3]], AppendTo[ts, {5., {}}], AppendTo[ts, {P, d[[2 ;; 3]]}]]], {d, nk["proj"]}];
   If[H =!= None,
     slots = H[[2]]; open = Table["h" <> ToString[p], {p, Length[slots]}];
     Do[With[{q = Flatten[Position[slots, slots[[p]]]]},
        Which[Length[q] == 2, If[p == q[[1]], AppendTo[ts, {Id10, {open[[q[[1]]]], open[[q[[2]]]]}}]], Length[q] == 1, ren[slots[[p]]] = open[[p]], True, Print["index used 3x in H"]; Abort[]]], {p, Length[slots]}];
     ts = {#[[1]], Replace[#[[2]], ren, {1}]} & /@ ts];
   With[{tal = Tally[Flatten[ts[[All, 2]]]]}, With[{bad = Join[Select[tal, (#[[2]] != 2 && !MemberQ[open, #[[1]]]) || (MemberQ[open, #[[1]]] && #[[2]] != 1) &],
        {#, 0} & /@ Complement[open, tal[[All, 1]]]]},
     If[bad =!= {}, Print["TraceCorrelator: index count problem ", bad, " in ", nk]; Abort[]]]];
   {ts, open}];
contractPair[{a_, ia_}, {b_, ib_}] := Module[{sh = Intersection[ia, ib], fa, fb, pa, pb, da, db, ds, A2, B2},
   fa = Select[ia, !MemberQ[sh, #] &]; fb = Select[ib, !MemberQ[sh, #] &];
   pa = Flatten[Join[Position[ia, #, {1}, 1] & /@ fa, Position[ia, #, {1}, 1] & /@ sh]];
   pb = Flatten[Join[Position[ib, #, {1}, 1] & /@ sh, Position[ib, #, {1}, 1] & /@ fb]];
   da = Dimensions[a][[Take[pa, Length[fa]]]]; ds = Dimensions[a][[Drop[pa, Length[fa]]]]; db = Dimensions[b][[Drop[pb, Length[sh]]]];
   A2 = ArrayReshape[Transpose[a, Ordering[pa]], {Times @@ da, Times @@ ds}];
   B2 = ArrayReshape[Transpose[b, Ordering[pb]], {Times @@ ds, Times @@ db}];
   {ArrayReshape[A2 . B2, Join[da, db]], Join[fa, fb]}];
contractNet[{ts0_, open_}] := Module[{ts = ts0, best, sz, r},
   While[True, best = Null;
     Do[If[IntersectingQ[ts[[i, 2]], ts[[j, 2]]],
        sz = Times @@ Join[Dimensions[ts[[i, 1]]][[Flatten[Position[ts[[i, 2]], Alternatives @@ Complement[ts[[i, 2]], ts[[j, 2]]]]]]],
                           Dimensions[ts[[j, 1]]][[Flatten[Position[ts[[j, 2]], Alternatives @@ Complement[ts[[j, 2]], ts[[i, 2]]]]]]]];
        If[best === Null || sz < best[[1]], best = {sz, i, j}]], {i, Length[ts]}, {j, i + 1, Length[ts]}];
     If[best === Null, Break[]];
     ts = Append[Delete[ts, {{best[[2]]}, {best[[3]]}}], contractPair[ts[[best[[2]]]], ts[[best[[3]]]]]]];
   r = Fold[{TensorProduct[#1[[1]], #2[[1]]], Join[#1[[2]], #2[[2]]]} &, {1., {}}, ts];
   If[open === {}, r[[1]], Transpose[r[[1]], PermutationList[FindPermutation[r[[2]], open]]]]];
keyArray[nk_, tv_] := With[{n = network[nk, tv]}, If[n === 0, 0, contractNet[n]]];

legs = {"A1", "A2", "A3", "A4"}; pairsS = Subsets[Range[4], {2}];
nullVec[w1_, w2_, w3_, lam_] := Module[{W = w1^2 + w2^2 + w3^2, v = ConstantArray[0, 10]}, v[[{10, 1, 2, 3, 4}]] = lam {1 - W, I (1 + W), 2 w1, 2 w2, 2 w3}; N[v]];
ansatzS[d_] := If[Total[d] == 0, {{}}, Select[Union[Sort /@ Tuples[pairsS, Total[d]/2]], Function[mono, Table[Count[Flatten[mono], i], {i, 4}] === d]]];
degs[nk_] := Table[Total[Function[b, If[b[[1]] === legs[[i]], 1 + Length[b[[4]]], 0]] /@ nk["bis"]] + Count[nk["derf"][[All, 1]], legs[[i]]], {i, 4}];
matchings[sl_List] := If[sl === {}, {{}}, With[{p = First[sl], rest = Rest[sl]},
    Join[Flatten[Table[Prepend[#, {"pair", p, q}] & /@ matchings[DeleteCases[rest, q]], {q, rest}], 1], Flatten[Table[Prepend[#, {"leg", p, kk}] & /@ matchings[rest], {kk, 4}], 1]]]];
(* slot groups gr: 1 = H slots, 2 = derivatives on H, 3 = q vectors; the symmetry group permutes slots within each group *)
blocksOf[gr_] := Flatten[Position[gr, #]] & /@ Union[gr];
classOf[lab_, p_, gr_] := Module[{e = SelectFirst[lab, (#[[1]] === "leg" && #[[2]] == p) || (#[[1]] === "pair" && (#[[2]] == p || #[[3]] == p)) &]},
   If[e[[1]] === "leg", e[[3]], With[{q = If[e[[2]] == p, e[[3]], e[[2]]]}, {"pair", Sort[{gr[[p]], gr[[q]]}]}]]];
structures[r_, d_, gr_] := Module[{out = <||>},
   Do[Module[{n = Table[Count[lab, {"leg", _, i}], {i, 4}], e, key}, e = d - n;
      If[Min[e] >= 0 && EvenQ[Total[e]] && ansatzS[e] =!= {},
        key = Table[Sort[classOf[lab, #, gr] & /@ b], {b, blocksOf[gr]}];
        If[!KeyExistsQ[out, key], out[key] = {lab, e}]]], {lab, matchings[Range[r]]}]; out];
symGroup[gr_] := Module[{bl = blocksOf[gr]},
   Function[choice, Module[{p = Range[Length[gr]]}, Do[p[[bl[[j]]]] = choice[[j]], {j, Length[bl]}]; p]] /@ Tuples[Permutations /@ bl]];
symm[X_, G_] := Mean[Transpose[X, #] & /@ G];
structArray[lab_, r_, tv_] := Module[{ts = {}},
   Do[If[l[[1]] === "leg", AppendTo[ts, {tv[legs[[l[[3]]]]], {l[[2]]}}], AppendTo[ts, {Id10, {l[[2]], l[[3]]}}]], {l, lab}];
   With[{o = Fold[{TensorProduct[#1[[1]], #2[[1]]], Join[#1[[2]], #2[[2]]]} &, {1., {}}, ts]}, Transpose[o[[1]], PermutationList[FindPermutation[o[[2]], Range[r]]]]]];
monoVal[mono_, tv_] := Times @@ (tv[legs[[#[[1]]]]] . tv[legs[[#[[2]]]]] & /@ mono);
monoSym[mono_] := Times @@ (Sm @@@ mono);
dummies = {Global`\[Rho], Global`\[Sigma], Global`\[Lambda], Global`\[Kappa]};
structExpr[{kind_, heads_}, lab_, gr_] := Module[{slot = <||>, di = 0, sl},
   Do[If[l[[1]] === "leg", slot[l[[2]]] = Global`k[l[[3]]], di++; slot[l[[2]]] = dummies[[di]]; slot[l[[3]]] = dummies[[di]]], {l, lab}];
   sl[g_] := Sort[slot /@ Flatten[Position[gr, g]]];
   Switch[kind, "Hc", heads["Hc"] @@ sl[1], "H", heads["ProfileX"][heads["H"] @@ sl[1], sl[2], 0, 0], _, 1] (Times @@ (heads["q"] /@ sl[3]))];
rat[x_] := Rationalize[Re[x], 10^-9] + I Rationalize[Im[x], 10^-9];
fitKey[nk_, confs_, nfit_, heads_] := Module[{d = degs[nk], H = nk["H"], r, G, sts, cols, X, M, sol, solR, pos, res, mons},
   If[H === None,
     mons = ansatzS[d]; X = keyArray[nk, #] & /@ confs;
     If[mons === {}, Return[If[Max[Abs[X]] == 0, {0, 0.}, {$Failed, 1.}], Module]];
     If[Max[Abs[X]] == 0, Return[{0, 0.}, Module]];
     M = Table[monoVal[m, c], {c, confs}, {m, mons}];
     sol = LeastSquares[M[[;; nfit]], X[[;; nfit]]]; solR = rat /@ sol;
     res = Max[Abs[M . solR - X]]/Max[Abs[X], 10^-300];
     {Total[MapThread[#1 monoSym[#2] &, {solR, mons}]], res},
     r = Length[H[[2]]]; G = symGroup[H[[3]]]; sts = structures[r, d, H[[3]]];
     SeedRandom[r]; pos = If[r <= 3, All, RandomSample[Range[10^r], 2500]];
     X = Table[With[{a = keyArray[nk, c]}, If[a === 0, ConstantArray[0., Table[10, r]], symm[a, G]]], {c, confs}];
     If[Max[Abs[Flatten[X]]] == 0, Return[{0, 0.}, Module]];
     cols = Flatten[KeyValueMap[Function[{key, le}, {le[[1]], #} & /@ ansatzS[le[[2]]]], sts], 1];
     M = Table[Flatten[symm[structArray[cl[[1]], r, c], G]] monoVal[cl[[2]], c], {c, confs}, {cl, cols}];
     sol = LeastSquares[Join @@ Table[Transpose[M[[ci]]][[pos]], {ci, nfit}], Join @@ Table[Flatten[X[[ci]]][[pos]], {ci, nfit}]];
     solR = rat /@ sol;
     res = Max[Table[Max[Abs[Transpose[M[[ci]]] . solR - Flatten[X[[ci]]]]], {ci, Length[confs]}]]/Max[Abs[Flatten[X]]];
     {Total[MapThread[#1 monoSym[#2[[2]]] structExpr[{H[[1]], heads}, #2[[1]], H[[3]]] &, {solR, cols}]], res}]];
mandel = {Sm[1, 2] -> Global`s, Sm[3, 4] -> Global`s, Sm[1, 3] -> Global`t, Sm[2, 4] -> Global`t, Sm[1, 4] -> -Global`s - Global`t, Sm[2, 3] -> -Global`s - Global`t};
headOf[e_, name_] := FirstCase[e, h_Symbol[___] /; SymbolName[h] === name :> h, None, {0, Infinity}, Heads -> True];

Options[TraceCorrelator] = {"Configurations" -> 16, "FitConfigurations" -> 12, "Verbose" -> True, "Invariants" -> "S", "Mandelstam" -> Automatic};
TraceCorrelator[expr_, OptionsPattern[]] := Module[{t0 = AbsoluteTime[], terms, coefK = <||>, keys, nks, confs, fits, heads, grp = <||>, vb = OptionValue["Verbose"], norm, isS, mrules, inv},
   heads = <|"ProfileX" -> headOf[expr, "ProfileX"], "H" -> headOf[expr, "H"], "Hc" -> headOf[expr, "Hc"],
     "q" -> FirstCase[expr, h_Symbol[_] /; SymbolName[h] === "q" :> h, None, {0, Infinity}, Heads -> True]|>;
   terms = sumTerms[expr];
   Do[With[{fs = fac[x]}, With[{kk = Times @@ Select[fs, tensQ]}, coefK[kk] = Lookup[coefK, Key[kk], 0] + Times @@ Select[fs, !tensQ[#] &]]], {x, terms}];
   If[!FreeQ[Values[coefK], _?(MemberQ[{"GammaAntisymmetricProductHold", "ProfileX", "F1", "F2"}, If[AtomQ[#], "", headName[#]]] || vecQ[#] &)], Print["TraceCorrelator: tensor inside a scalar factor -- Expand the input first"]; Abort[]];
   keys = Keys[coefK];
   nks = If[!FreeQ[#, Power[f_ /; MemberQ[{"der", "k1", "k2", "k3", "k4"}, headName[f]], 2]], "null", neutral[#]] & /@ keys;
   SeedRandom[2026];
   confs = Table[AssociationThread[legs -> Table[Module[{rr = RandomInteger[{-3, 3}, 3]}, nullVec[rr[[1]], rr[[2]], rr[[3]], RandomChoice[{1, 2, -1}]]], 4]], OptionValue["Configurations"]];
   If[vb, Print["TraceCorrelator: ", Length[terms], " terms, ", Length[keys], " gamma structures"]];
   fits = Table[If[nks[[i]] === "null", {0, 0.}, fitKey[nks[[i]], confs, OptionValue["FitConfigurations"], heads]], {i, Length[keys]}];
   If[!FreeQ[fits[[All, 1]], $Failed], Print["TraceCorrelator: a structure has no admissible momentum monomial but is nonzero"]; Abort[]];
   With[{bad = Select[Transpose[{fits[[All, 2]], fits[[All, 1]]}], #[[1]] > 10^-8 && #[[2]] =!= 0 &]},
     If[bad =!= {}, Print["TraceCorrelator: WARNING ", Length[bad], " fits with residual > 1e-8"]]];
   isS[x_] := !FreeQ[x, heads["ProfileX"] | heads["Hc"]] && heads["ProfileX"] =!= None;
   norm[v_] := Module[{e = Expand[v], c}, c = First[sumTerms[e]] /. {x_ /; NumericQ[x] :> x, Times[cc_?NumericQ, __] :> cc, _ :> 1}; {c, Expand[e/c]}];
   (* invariant notation: "S" (default) k_i.k_j = -S[i,j], since S[i,j] = dot[der[Ai], der[Aj]] and a derivative on A_i is I k_i;
      "Mandelstam" = old s, t rules (momentum conservation); "dot" = dot[ki, kj]. Old option "Mandelstam" -> True/False still works. *)
   inv = Switch[OptionValue["Mandelstam"], True, "Mandelstam", False, "dot", _, OptionValue["Invariants"]];
   mrules = Switch[inv,
     "Mandelstam", mandel,
     "dot", Module[{dh = FirstCase[expr, h_Symbol /; SymbolName[h] === "dot", Symbol["Global`dot"], {0, Infinity}, Heads -> True],
        ks = Table[FirstCase[expr, x_Symbol /; SymbolName[x] === "k" <> ToString[i], Symbol["Global`k" <> ToString[i]], {0, Infinity}, Heads -> True], {i, 4}]},
       {Sm[i_, j_] :> dh[ks[[i]], ks[[j]]]}],   (* reuse the dot and k1..k4 symbols of the input *)
     "S", With[{sh = FirstCase[expr, h_Symbol[_Integer, _Integer] /; SymbolName[h] === "S" :> h, Symbol["Global`S"], {0, Infinity}, Heads -> True]},
       {Sm[i_, j_] :> -sh[i, j]}],
     _, Print["TraceCorrelator: unknown \"Invariants\" value ", inv]; Abort[]];
   Do[If[fits[[i, 1]] =!= 0, With[{nv = norm[fits[[i, 1]] /. mrules]}, grp[nv[[2]]] = Lookup[grp, Key[nv[[2]]], 0] + nv[[1]] coefK[keys[[i]]]]], {i, Length[keys]}];
   If[vb, Print["TraceCorrelator: ", Count[fits[[All, 1]], Except[0]], " nonzero structures, ", Length[grp], " distinct traced values; max fit residual ",
      Max[Pick[fits[[All, 2]], (# =!= 0) & /@ fits[[All, 1]]] /. {} -> {0}], "; ", Round[AbsoluteTime[] - t0], " s"]];
   Total[KeyValueMap[#1 #2 &, grp]]];

End[];
EndPackage[];
