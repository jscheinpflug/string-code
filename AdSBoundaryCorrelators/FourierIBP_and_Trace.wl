(* ::Package:: *)

(* ======================================================================================================
   FourierIBP_and_Trace.wl  --  the whole post-processing pipeline in one file, commented.   2026-12-17

   What this file does, in order:
     PART 0  paths, switches
     PART 1  the gamma-trace engine (gammaTrace.wl, verbatim apart from comments and the matrix path)
     PART 2  four-point: S1 rule, trace, strip KN                     (AxionFourier.nb cell 1)
     PART 3  corrected axions: Fourier integration by parts           (AxionFourier.nb cell 2 + corrAxX0.wls)
     PART 4  five-point metric: S1/S2 rules, trace, strip KN          (4ptSFTAdSCorrelators.nb "2nd order" + the
                                                                       missing run5S step, regenerated)
     PART 5  five-point metric: Fourier integration by parts "IBP34"  (4ptSFTAdSCorrelators.nb "Regularization"
                                                                       + ibp34X0.wls + fixSign.wls)
     PART 6  five-point metric: eps -> 0 split                        (split5.wls)
     PART 7  dictionary to the paper

   Every step ends with a CHECK line that compares with the stored .m file it reproduces.
   NOTHING IS EXPORTED: the file only reads the pipeline folder.

   Run:   wolframscript -file FourierIBP_and_Trace.wl      (fresh kernel; parts 4-6 are slow, see switches)

   Conventions used throughout (StringCode labels):
     leg  A1 at 1/eps   = paper phi_4
          A2 at 0       = paper phi_1
          A3 at 1       = paper phi_3
          A4 at z       = paper phi_2           i.e. StringCode leg k = paper leg sigma[k], sigma = {4,1,3,2}
     S[i,j] = dot[der[Ai],der[Aj]] = K_i.K_j,  K_i = I k_i = -omega_i p_i  the eigenvalue of a derivative on leg i
     zero mode x0 = xA + xS (AdS5 + S5 parts);  XK[j] = xA.K_j,  XA2 = xA.xA,  XS2 = xS.xS
   ====================================================================================================== *)

(* ======================================================================================================
   PART 0.  Paths and switches
   ====================================================================================================== *)

sc = "/Users/joaogomide/Documents/Notebooks/AdSVirasoroShapiro/string-code pipeline/";(* all .m data *)

tdir = sc <> "traceScripts/";(* matsData.wxf *)

run5ptTrace = False;(* PART 4: trace of the 5pt metric correlator, ~5 min. False -> load the stored traced file *)

run5ptIBP = False;(* PART 5: IBP34 with zero mode, long (21582 terms).  False -> skip parts 5 and 6        *)

run5ptSplit = False;(* PART 6: eps^0 split, needs PART 5                                                    *)

t00 = AbsoluteTime[];

tm[s_] :=
    Print[s, "   [", Round[AbsoluteTime[] - t00], " s]"];

check[name_, test_] :=
    Print["CHECK  ", name, ":  ", test];

(* ======================================================================================================
   PART 1.  The gamma-trace engine  (= traceScripts/gammaTrace.wl)

   Input : an Expanded sum of products, as exported from StringCode, after the S1/S2 rules.
   Output: the same correlator with every gamma-matrix structure replaced by its value, a polynomial in
           the invariants k_i.k_j (and in H, q if the metric profile is present).

   Algorithm:
     (a) split every term into  [tensor part] x [scalar coefficient], and add up the coefficients of
         identical tensor parts                                              -> coefK in TraceCorrelator
     (b) bring each tensor part to a normal form (which chains, which bispinors, which derivatives, H slots)
                                                                             -> neutral
     (c) evaluate it as a network of explicit 16x16 (spinor) and 10x10 (vector) matrices, at 16 random
         configurations of four null momenta in AdS5                         -> network, contractNet
     (d) least-squares fit the 16 numbers to all monomials in k_i.k_j with the right degree in each leg
         (fit on 12, test on all 16), rationalize to 1e-9                    -> fitKey
     (e) rename k_i.k_j into the chosen invariants and sum                   -> TraceCorrelator

   The fit is exact (not an approximation) because each structure is a polynomial of known degree in the
   momenta and the configurations are generic; the printed residual must be ~1e-15.
   ====================================================================================================== *)

BeginPackage["GammaTrace`"];

TraceCorrelator::usage = "TraceCorrelator[expr] evaluates all gamma-matrix traces of the correlator expr; options \"Configurations\" (16), \"FitConfigurations\" (12), \"Verbose\" (True), \"Invariants\" (\"S\": k_i.k_j -> -S[i, j] with S[i, j] = dot[der[Ai], der[Aj]], the six i < j independent, no momentum conservation; \"Mandelstam\": the old s, t rules with conservation; \"dot\": dot[ki, kj]).";

Begin["`Private`"];

(* ---- explicit matrices, produced from StringCode's own gamma basis (traceScripts/mats.wls) ----
   L      : 16x16x10, the matrices (L^mu)_{alpha beta}
   Dup    : 16x16, the change of basis draft -> StringCode bispinor convention, X_sc = Dup^T . X_draft . Dup
   F      : the flux bispinor, F(draft) = -L^10 U^1 L^2 U^3 L^4
   chainTab: StringCode's matrix for every GammaAntisymmetricProductHold link pattern
   CUD/CDU: the charge-conjugation matrices for a bare chain {} between opposite chiralities *)

$dir = Global`tdir;

mats = Import[FileNameJoin[{$dir, "matsData.wxf"}]];

LLn = N[mats["L"]]; Dn = N[mats["Dup"]]; Fsc = Transpose[Dn] . N[mats["F"]] . Dn;

chainN = Association[KeyValueMap[#1 -> N[Normal[#2]]&, mats["chainTab"]]];

CUDn = N[mats["CUD"]]; CDUn = N[mats["CDU"]]; Id16 = IdentityMatrix[16]; Id10 = N[IdentityMatrix[10]];

(* AdS5 directions are the labels 10,1,2,3,4; PA, PS are the AdS5 and S5 projectors (trace 5 each) *)

PAn =
    N[
        DiagonalMatrix[
            Table[
                If[MemberQ[{10, 1, 2, 3, 4}, m],
                    1
                    ,
                    0
                ]
                ,
                {m, 10}
            ]
        ]
    ]; PSn = Id10 - PAn;

(* axion bispinor of leg with momentum v:  A = v.L, in StringCode's convention *)

xsc[v_] :=
    Transpose[Dn] . (v . LLn) . Dn;

(* ---- (a) recognising tensor factors ---- *)

fac[x_] :=
    If[Head[x] === Times,
        List @@ x
        ,
        {x}
    ];

sumTerms[x_] :=
    If[Head[x] === Plus,
        List @@ x
        ,
        {x}
    ];

nm[x_Symbol] :=
    SymbolName[x]; nm[x_] :=
    ToString[x, InputForm];

headName[f_] :=
    If[AtomQ[Head[f]],
        If[Head[Head[f]] === Symbol,
            SymbolName[Head[f]]
            ,
            "?"
        ]
        ,
        If[AtomQ[Head[Head[f]]] && Head[Head[Head[f]]] === Symbol,
            SymbolName[Head[Head[f]]]
            ,
            "?"
        ]
    ];

vecHeads = {"k1", "k2", "k3", "k4", "q"};(* explicit vectors k_i[mu], q[mu] (from S2) *)

tensorHeads = Join[{"GammaAntisymmetricProductHold", "R", "F1", "F2", "Hc", "\[Delta]", "PA", "PS", "der"
    }, vecHeads];

vecQ[x_] :=
    !AtomQ[x] && Length[x] == 1 && MemberQ[vecHeads, headName[x]];

tensQ[x_] :=
    (MemberQ[tensorHeads, headName[x]] && (!MemberQ[vecHeads, headName[x]] || vecQ[x])) || (Head[x] ===
         Power && tensQ[x[[1]]]);

linkSig[l_] :=
    If[AtomQ[l],
        SymbolName[l] /. {"CUDHold" -> "CUD", "CDUHold" -> "CDU"}
        ,
        SymbolName[Head[l]] /. {"GammaDUHold" -> "DU", "GammaUDHold" -> "UD"}
    ];

(* ---- (b) normal form of one tensor structure ----
   ch  : gamma chains {link types, vector indices, spinor index in, spinor index out}
   bi  : bispinor profiles {leg, alpha, beta, derivative indices}
   df  : derivatives / explicit momenta {leg, index}
   H   : the metric profile (kept symbolic) with its slots; slot groups 1 = H indices, 2 = derivatives on H, 3 = q's
   dl  : 10d deltas,  pr : projectors PA/PS *)

neutral[k_] :=
    Module[{ch = {}, bi = {}, df = {}, H = None, dl = {}, pr = {}, qs = {}, fs},
        fs =
            Flatten[
                If[Head[#] === Power && IntegerQ[#[[2]]] && #[[2]] > 0,
                        ConstantArray[#[[1]], #[[2]]]
                        ,
                        {#}
                    ]& /@ fac[k]
                ,
                1
            ];
        Do[
            Switch[headName[f],
                "k1" | "k2" | "k3" | "k4",
                    AppendTo[df, {"A" <> StringDrop[headName[f], 1], nm[f[[1]]]}]
                ,
                "q",
                    AppendTo[qs, nm[f[[1]]]]
                ,
                "GammaAntisymmetricProductHold",
                    AppendTo[ch, {linkSig /@ f[[1]], nm /@ Cases[f[[1]], _[x_] :> x], nm[f[[2]]], nm[
                        f[[3]]]}]
                ,
                "R",
                    Do[
                        With[{x = p[[1]], kn = SymbolName[Head[p[[1]]]]},
                            If[kn === "H",
                                H = {"H", Join[nm /@ List @@ x, nm /@ p[[2]]]}
                                ,
                                AppendTo[bi, {kn, nm[x[[1]]], nm[x[[2]]], nm /@ p[[2]]}]
                            ]
                        ]
                        ,
                        {p, List @@ f}
                    ]
                ,
                "F1" | "F2",
                    AppendTo[bi, {"F", nm[f[[1]]], nm[f[[2]]], {}}]
                ,
                "Hc",
                    H = {"Hc", nm /@ List @@ f}
                ,
                "der",
                    AppendTo[df, {SymbolName[Head[f[[0, 1]]]], nm[f[[1]]]}]
                ,
                "\[Delta]",
                    AppendTo[dl, {nm[f[[1]]], nm[f[[2]]]}]
                ,
                "PA" | "PS",
                    AppendTo[pr, {SymbolName[Head[f]], nm[f[[1]]], nm[f[[2]]]}]
                ,
                _,
                    Print["TraceCorrelator: unknown tensor factor ", f];
                    Abort[]
            ]
            ,
            {f, fs}
        ];
        H =
            Which[
                H === None && qs === {},
                    None
                ,
                H === None,
                    {"none", qs, ConstantArray[3, Length[qs]]}
                ,
                True,
                    {H[[1]], Join[H[[2]], qs], Join[{1, 1}, ConstantArray[2, Length[H[[2]]] - 2], ConstantArray[
                        3, Length[qs]]]}
            ];
        <|"chains" -> ch, "bis" -> bi, "derf" -> df, "H" -> H, "deltas" -> dl, "proj" -> pr|>
    ];

(* ---- (c) build the tensor network for given numerical momenta tv = <|"A1" -> k1vec, ...|> ----
   Each spinor index gets a chirality ("c" chiral, "a" antichiral) from the bispinors (chiral-chiral) and the
   chain endpoints; a bare chain {} is then delta (same chirality) or CUD/CDU (opposite chirality).
   The H slots are left open; the result is an array over the open H slots. *)

rowChi = <|"CUD" -> "c", "CDU" -> "a", "DU" -> "a", "UD" -> "c"|>; colChi = <|"CUD" -> "a", "CDU" -> 
    "c", "DU" -> "c", "UD" -> "a"|>;

network[nk_, tv_] :=
    Module[{chi = <||>, ts = {}, set, bare, open = {}, H = nk["H"], slots, ren = <||>},
        set[i_, c_] :=
            If[KeyExistsQ[chi, i] && chi[i] =!= c,
                Print["chirality clash at ", i];
                Abort[]
                ,
                chi[i] = c
            ];
        Do[
            set[b[[2]], "c"];
            set[b[[3]], "c"]
            ,
            {b, nk["bis"]}
        ];
        Do[
            If[c[[1]] =!= {},
                set[c[[3]], rowChi[c[[1, 1]]]];
                set[c[[4]], colChi[c[[1, -1]]]]
            ]
            ,
            {c, nk["chains"]}
        ];
        bare = Select[nk["chains"], #[[1]] === {}&];
        Do[
            Do[
                Which[
                    KeyExistsQ[chi, c[[3]]] && !KeyExistsQ[chi, c[[4]]],
                        chi[c[[4]]] = chi[c[[3]]]
                    ,
                    !KeyExistsQ[chi, c[[3]]] && KeyExistsQ[chi, c[[4]]],
                        chi[c[[3]]] = chi[c[[4]]]
                ]
                ,
                {c, bare}
            ]
            ,
            {3}
        ];
        Do[
            If[c[[1]] === {},
                If[!KeyExistsQ[chi, c[[3]]] || !KeyExistsQ[chi, c[[4]]],
                    Print["undetermined chirality ", c];
                    Abort[]
                ];
                AppendTo[
                    ts
                    ,
                    {
                        Switch[{chi[c[[3]]], chi[c[[4]]]},
                            {"c", "a"},
                                CUDn
                            ,
                            {"a", "c"},
                                CDUn
                            ,
                            _,
                                Id16
                        ]
                        ,
                        {c[[3]], c[[4]]}
                    }
                ]
                ,
                If[!DuplicateFreeQ[c[[2]]],
                    Return[0, Module]
                ];(* antisymmetric product with a repeated index = 0 *)
                AppendTo[ts, {chainN[c[[1]]], Join[c[[2]], {c[[3]], c[[4]]}]}]
            ]
            ,
            {c, nk["chains"]}
        ];
        Do[
            If[b[[1]] === "F",
                AppendTo[ts, {Fsc, {b[[2]], b[[3]]}}]
                ,
                AppendTo[ts, {xsc[tv[b[[1]]]], {b[[2]], b[[3]]}}];
                Do[AppendTo[ts, {tv[b[[1]]], {d}}], {d, b[[4]]}]
            ]
            ,
            {b, nk["bis"]}
        ];
        Do[AppendTo[ts, {tv[d[[1]]], {d[[2]]}}], {d, nk["derf"]}];
        Do[
            If[d[[1]] === d[[2]],
                AppendTo[ts, {10., {}}]
                ,
                AppendTo[ts, {Id10, d}]
            ]
            ,
            {d, nk["deltas"]}
        ];
        Do[
            With[{
                P =
                    If[d[[1]] === "PA",
                        PAn
                        ,
                        PSn
                    ]
            },
                If[d[[2]] === d[[3]],
                    AppendTo[ts, {5., {}}]
                    ,
                    AppendTo[ts, {P, d[[2 ;; 3]]}]
                ]
            ]
            ,
            {d, nk["proj"]}
        ];
        If[H =!= None,
            slots = H[[2]];
            open = Table["h" <> ToString[p], {p, Length[slots]}];
            Do[
                With[{q = Flatten[Position[slots, slots[[p]]]]},
                    Which[
                        Length[q] == 2,
                            If[p == q[[1]],
                                AppendTo[ts, {Id10, {open[[q[[1]]]], open[[q[[2]]]]}}]
                            ]
                        ,
                        Length[q] == 1,
                            ren[slots[[p]]] = open[[p]]
                        ,
                        True,
                            Print["index used 3x in H"];
                            Abort[]
                    ]
                ]
                ,
                {p, Length[slots]}
            ];
            ts = {#[[1]], Replace[#[[2]], ren, {1}]}& /@ ts
        ];
        (* every summed index must appear exactly twice, every open H slot once *)
        With[{tal = Tally[Flatten[ts[[All, 2]]]]},
            With[{bad = Join[Select[tal, (#[[2]] != 2 && !MemberQ[open, #[[1]]]) || (MemberQ[open, #[[
                1]]] && #[[2]] != 1)&], {#, 0}& /@ Complement[open, tal[[All, 1]]]]},
                If[bad =!= {},
                    Print["TraceCorrelator: index count problem ", bad, " in ", nk];
                    Abort[]
                ]
            ]
        ];
        {ts, open}
    ];

(* contract two tensors over their shared indices (reshape + matrix product) *)

contractPair[{a_, ia_}, {b_, ib_}] :=
    Module[{sh = Intersection[ia, ib], fa, fb, pa, pb, da, db, ds, A2, B2},
        fa = Select[ia, !MemberQ[sh, #]&];
        fb = Select[ib, !MemberQ[sh, #]&];
        pa = Flatten[Join[Position[ia, #, {1}, 1]& /@ fa, Position[ia, #, {1}, 1]& /@ sh]];
        pb = Flatten[Join[Position[ib, #, {1}, 1]& /@ sh, Position[ib, #, {1}, 1]& /@ fb]];
        da = Dimensions[a][[Take[pa, Length[fa]]]];
        ds = Dimensions[a][[Drop[pa, Length[fa]]]];
        db = Dimensions[b][[Drop[pb, Length[sh]]]];
        A2 = ArrayReshape[Transpose[a, Ordering[pa]], {Times @@ da, Times @@ ds}];
        B2 = ArrayReshape[Transpose[b, Ordering[pb]], {Times @@ ds, Times @@ db}];
        {ArrayReshape[A2 . B2, Join[da, db]], Join[fa, fb]}
    ];

(* greedy contraction: always contract the pair with the smallest result *)

contractNet[{ts0_, open_}] :=
    Module[{ts = ts0, best, sz, r},
        While[
            True
            ,
            best = Null;
            Do[
                If[IntersectingQ[ts[[i, 2]], ts[[j, 2]]],
                    sz = Times @@ Join[Dimensions[ts[[i, 1]]][[Flatten[Position[ts[[i, 2]], Alternatives
                         @@ Complement[ts[[i, 2]], ts[[j, 2]]]]]]], Dimensions[ts[[j, 1]]][[Flatten[Position[ts[[j, 2]], Alternatives
                         @@ Complement[ts[[j, 2]], ts[[i, 2]]]]]]]];
                    If[best === Null || sz < best[[1]],
                        best = {sz, i, j}
                    ]
                ]
                ,
                {i, Length[ts]}
                ,
                {j, i + 1, Length[ts]}
            ];
            If[best === Null,
                Break[]
            ];
            ts = Append[Delete[ts, {{best[[2]]}, {best[[3]]}}], contractPair[ts[[best[[2]]]], ts[[best
                [[3]]]]]]
        ];
        r = Fold[{TensorProduct[#1[[1]], #2[[1]]], Join[#1[[2]], #2[[2]]]}&, {1., {}}, ts];
        If[open === {},
            r[[1]]
            ,
            Transpose[r[[1]], PermutationList[FindPermutation[r[[2]], open]]]
        ]
    ];

keyArray[nk_, tv_] :=
    With[{n = network[nk, tv]},
        If[n === 0,
            0
            ,
            contractNet[n]
        ]
    ];

(* ---- (d) the fit ----
   nullVec: a null vector in AdS5 (labels 10,1,2,3,4), lam (1-W, I(1+W), 2w1, 2w2, 2w3), W = w.w
   ansatzS[d]: all monomials prod (k_i.k_j), i<j, in which leg i appears d_i times
   degs: the degree of a structure in each leg (bispinor + its derivatives + explicit momenta) *)

legs = {"A1", "A2", "A3", "A4"}; pairsS = Subsets[Range[4], {2}];

nullVec[w1_, w2_, w3_, lam_] :=
    Module[{W = w1^2 + w2^2 + w3^2, v = ConstantArray[0, 10]},
        v[[{10, 1, 2, 3, 4}]] = lam {1 - W, I (1 + W), 2 w1, 2 w2, 2 w3};
        N[v]
    ];

ansatzS[d_] :=
    If[Total[d] == 0,
        {{}}
        ,
        Select[
            Union[Sort /@ Tuples[pairsS, Total[d] / 2]]
            ,
            Function[mono,
                Table[Count[Flatten[mono], i], {i, 4}] === d
            ]
        ]
    ];

degs[nk_] :=
    Table[
        Total[
                Function[b,
                        If[b[[1]] === legs[[i]],
                            1 + Length[b[[4]]]
                            ,
                            0
                        ]
                    ] /@ nk["bis"]
            ] + Count[nk["derf"][[All, 1]], legs[[i]]]
        ,
        {i, 4}
    ];

(* with H open: each H slot is either contracted with a leg momentum ("leg") or paired with another slot ("pair");
   the ansatz is all such assignments times momentum monomials, symmetrized over the slot symmetry group *)

matchings[sl_List] :=
    If[sl === {},
        {{}}
        ,
        With[{p = First[sl], rest = Rest[sl]},
            Join[Flatten[Table[Prepend[#, {"pair", p, q}]& /@ matchings[DeleteCases[rest, q]], {q, rest
                }], 1], Flatten[Table[Prepend[#, {"leg", p, kk}]& /@ matchings[rest], {kk, 4}], 1]]
        ]
    ];

blocksOf[gr_] :=
    Flatten[Position[gr, #]]& /@ Union[gr];

classOf[lab_, p_, gr_] :=
    Module[{e = SelectFirst[lab, (#[[1]] === "leg" && #[[2]] == p) || (#[[1]] === "pair" && (#[[2]] ==
         p || #[[3]] == p))&]},
        If[e[[1]] === "leg",
            e[[3]]
            ,
            With[{
                q =
                    If[e[[2]] == p,
                        e[[3]]
                        ,
                        e[[2]]
                    ]
            },
                {"pair", Sort[{gr[[p]], gr[[q]]}]}
            ]
        ]
    ];

structures[r_, d_, gr_] :=
    Module[{out = <||>},
        Do[
            Module[{n = Table[Count[lab, {"leg", _, i}], {i, 4}], e, key},
                e = d - n;
                If[Min[e] >= 0 && EvenQ[Total[e]] && ansatzS[e] =!= {},
                    key = Table[Sort[classOf[lab, #, gr]& /@ b], {b, blocksOf[gr]}];
                    If[!KeyExistsQ[out, key],
                        out[key] = {lab, e}
                    ]
                ]
            ]
            ,
            {lab, matchings[Range[r]]}
        ];
        out
    ];

symGroup[gr_] :=
    Module[{bl = blocksOf[gr]},
        Function[choice,
                Module[{p = Range[Length[gr]]},
                    Do[p[[bl[[j]]]] = choice[[j]], {j, Length[bl]}];
                    p
                ]
            ] /@ Tuples[Permutations /@ bl]
    ];

symm[X_, G_] :=
    Mean[Transpose[X, #]& /@ G];

structArray[lab_, r_, tv_] :=
    Module[{ts = {}},
        Do[
            If[l[[1]] === "leg",
                AppendTo[ts, {tv[legs[[l[[3]]]]], {l[[2]]}}]
                ,
                AppendTo[ts, {Id10, {l[[2]], l[[3]]}}]
            ]
            ,
            {l, lab}
        ];
        With[{o = Fold[{TensorProduct[#1[[1]], #2[[1]]], Join[#1[[2]], #2[[2]]]}&, {1., {}}, ts]},
            Transpose[o[[1]], PermutationList[FindPermutation[o[[2]], Range[r]]]]
        ]
    ];

monoVal[mono_, tv_] :=
    Times @@ (tv[legs[[#[[1]]]]] . tv[legs[[#[[2]]]]]& /@ mono);

monoSym[mono_] :=
    Times @@ (Sm @@@ mono);(* Sm[i,j] = k_i.k_j, renamed in (e) *)

dummies = {Global`\[Rho], Global`\[Sigma], Global`\[Lambda], Global`\[Kappa]};

(* symbolic form of an H structure: H(k_i, k_j), H(rho, rho) ... with q's *)

structExpr[{kind_, heads_}, lab_, gr_] :=
    Module[{slot = <||>, di = 0, sl},
        Do[
            If[l[[1]] === "leg",
                slot[l[[2]]] = Global`k[l[[3]]]
                ,
                di++;
                slot[l[[2]]] = dummies[[di]];
                slot[l[[3]]] = dummies[[di]]
            ]
            ,
            {l, lab}
        ];
        sl[g_] := Sort[slot /@ Flatten[Position[gr, g]]];
        Switch[kind,
                "Hc",
                    heads["Hc"] @@ sl[1]
                ,
                "H",
                    heads["ProfileX"][heads["H"] @@ sl[1], sl[2], 0, 0]
                ,
                _,
                    1
            ] (Times @@ (heads["q"] /@ sl[3]))
    ];

rat[x_] :=
    Rationalize[Re[x], 10^-9] + I Rationalize[Im[x], 10^-9];

fitKey[nk_, confs_, nfit_, heads_] :=
    Module[{d = degs[nk], H = nk["H"], r, G, sts, cols, X, M, sol, solR, pos, res, mons},
        If[H === None,
            (* scalar structure: values X at each configuration = sum_mono c_mono * mono(config) *)
            mons = ansatzS[d];
            X = keyArray[nk, #]& /@ confs;
            If[mons === {},
                Return[
                    If[Max[Abs[X]] == 0,
                        {0, 0.}
                        ,
                        {$Failed, 1.}
                    ]
                    ,
                    Module
                ]
            ];
            If[Max[Abs[X]] == 0,
                Return[{0, 0.}, Module]
            ];
            M = Table[monoVal[m, c], {c, confs}, {m, mons}];
            sol = LeastSquares[M[[ ;; nfit]], X[[ ;; nfit]]];
            solR = rat /@ sol;
            res = Max[Abs[M . solR - X]] / Max[Abs[X], 10^-300];(* tested on all configurations *)
            {Total[MapThread[#1 monoSym[#2]&, {solR, mons}]], res}
            ,
            (* H structure: fit every component of the open-slot array *)
            r = Length[H[[2]]];
            G = symGroup[H[[3]]];
            sts = structures[r, d, H[[3]]];
            SeedRandom[r];
            pos =
                If[r <= 3,
                    All
                    ,
                    RandomSample[Range[10^r], 2500]
                ];
            X =
                Table[
                    With[{a = keyArray[nk, c]},
                        If[a === 0,
                            ConstantArray[0., Table[10, r]]
                            ,
                            symm[a, G]
                        ]
                    ]
                    ,
                    {c, confs}
                ];
            If[Max[Abs[Flatten[X]]] == 0,
                Return[{0, 0.}, Module]
            ];
            cols =
                Flatten[
                    KeyValueMap[
                        Function[{key, le},
                            {le[[1]], #}& /@ ansatzS[le[[2]]]
                        ]
                        ,
                        sts
                    ]
                    ,
                    1
                ];
            M = Table[Flatten[symm[structArray[cl[[1]], r, c], G]] monoVal[cl[[2]], c], {c, confs}, {
                cl, cols}];
            sol = LeastSquares[Join @@ Table[Transpose[M[[ci]]][[pos]], {ci, nfit}], Join @@ Table[Flatten[
                X[[ci]]][[pos]], {ci, nfit}]];
            solR = rat /@ sol;
            res = Max[Table[Max[Abs[Transpose[M[[ci]]] . solR - Flatten[X[[ci]]]]], {ci, Length[confs
                ]}]] / Max[Abs[Flatten[X]]];
            {Total[MapThread[#1 monoSym[#2[[2]]] structExpr[{H[[1]], heads}, #2[[1]], H[[3]]]&, {solR,
                 cols}]], res}
        ]
    ];

mandel = {Sm[1, 2] -> Global`s, Sm[3, 4] -> Global`s, Sm[1, 3] -> Global`t, Sm[2, 4] -> Global`t, Sm[
    1, 4] -> -Global`s - Global`t, Sm[2, 3] -> -Global`s - Global`t};

headOf[e_, name_] :=
    FirstCase[e, h_Symbol[___] /; SymbolName[h] === name :> h, None, {0, Infinity}, Heads -> True];

(* ---- (e) driver ---- *)

Options[TraceCorrelator] = {"Configurations" -> 16, "FitConfigurations" -> 12, "Verbose" -> True, "Invariants"
     -> "S", "Mandelstam" -> Automatic};

TraceCorrelator[expr_, OptionsPattern[]] :=
    Module[{t0 = AbsoluteTime[], terms, coefK = <||>, keys, nks, confs, fits, heads, grp = <||>, vb =
         OptionValue["Verbose"], norm, mrules, inv},
        heads = <|"ProfileX" -> headOf[expr, "ProfileX"], "H" -> headOf[expr, "H"], "Hc" -> headOf[expr,
             "Hc"], "q" -> FirstCase[expr, h_Symbol[_] /; SymbolName[h] === "q" :> h, None, {0, Infinity}, Heads 
            -> True]|>;
        terms = sumTerms[expr];
        (* (a) group by tensor structure *)
        Do[
            With[{fs = fac[x]},
                With[{kk = Times @@ Select[fs, tensQ]},
                    coefK[kk] = Lookup[coefK, Key[kk], 0] + Times @@ Select[fs, !tensQ[#]&]
                ]
            ]
            ,
            {x, terms}
        ];
        If[!FreeQ[
            Values[coefK]
            ,
            _ ?
                (
                    MemberQ[
                            {"GammaAntisymmetricProductHold", "ProfileX", "F1", "F2"}
                            ,
                            If[AtomQ[#],
                                ""
                                ,
                                headName[#]
                            ]
                        ] || vecQ[#]&
                )
        ],
            Print["TraceCorrelator: tensor inside a scalar factor -- Expand the input first"];
            Abort[]
        ];
        keys = Keys[coefK];
(* (b) normal forms.  Guard: a structure with an explicit k_i^2 is 0 (null legs).  This never fires on the
    
   4pt, 5pt or 6pt inputs (checked 2026-12-17: zero such terms); it only prevents an abort in (d). *)
    
        nks =
            If[!FreeQ[#, Power[f_ /; MemberQ[{"der", "k1", "k2", "k3", "k4"}, headName[f]], 2]],
                    "null"
                    ,
                    neutral[#]
                ]& /@ keys;
        (* (c) 16 random null-momentum configurations, fixed seed *)
        SeedRandom[2026];
        confs =
            Table[
                AssociationThread[
                    legs ->
                        Table[
                            Module[{rr = RandomInteger[{-3, 3}, 3]},
                                nullVec[rr[[1]], rr[[2]], rr[[3]], RandomChoice[{1, 2, -1}]]
                            ]
                            ,
                            4
                        ]
                ]
                ,
                OptionValue["Configurations"]
            ];
        If[vb,
            Print["TraceCorrelator: ", Length[terms], " terms, ", Length[keys], " gamma structures"]
        ];
        (* (d) fit each structure *)
        fits =
            Table[
                If[nks[[i]] === "null",
                    {0, 0.}
                    ,
                    fitKey[nks[[i]], confs, OptionValue["FitConfigurations"], heads]
                ]
                ,
                {i, Length[keys]}
            ];
        If[!FreeQ[fits[[All, 1]], $Failed],
            Print["TraceCorrelator: a structure has no admissible momentum monomial but is nonzero"];
                
            Abort[]
        ];
        With[{bad = Select[Transpose[{fits[[All, 2]], fits[[All, 1]]}], #[[1]] > 10^-8 && #[[2]] =!= 
            0&]},
            If[bad =!= {},
                Print["TraceCorrelator: WARNING ", Length[bad], " fits with residual > 1e-8"]
            ]
        ];
        norm[v_] :=
            Module[{e = Expand[v], c},
                c = First[sumTerms[e]] /. {x_ /; NumericQ[x] :> x, Times[cc_?NumericQ, __] :> cc, _ :>
                     1};
                {c, Expand[e / c]}
            ];
        (* (e) invariants.  "S" (default): k_i.k_j -> -S[i,j], because S[i,j] = der.der and a derivative on A_i is I k_i 
            *)
        inv =
            Switch[OptionValue["Mandelstam"],
                True,
                    "Mandelstam"
                ,
                False,
                    "dot"
                ,
                _,
                    OptionValue["Invariants"]
            ];
        mrules =
            Switch[inv,
                "Mandelstam",
                    mandel
                ,
                "dot",
                    Module[{dh = FirstCase[expr, h_Symbol /; SymbolName[h] === "dot", Symbol["Global`dot"
                        ], {0, Infinity}, Heads -> True], ks = Table[FirstCase[expr, x_Symbol /; SymbolName[x] === "k" <> ToString[
                        i], Symbol["Global`k" <> ToString[i]], {0, Infinity}, Heads -> True], {i, 4}]},
                        {Sm[i_, j_] :> dh[ks[[i]], ks[[j]]]}
                    ]
                ,
                "S",
                    With[{sh = FirstCase[expr, h_Symbol[_Integer, _Integer] /; SymbolName[h] === "S" 
                        :> h, Symbol["Global`S"], {0, Infinity}, Heads -> True]},
                        {Sm[i_, j_] :> -sh[i, j]}
                    ]
                ,
                _,
                    Print["TraceCorrelator: unknown \"Invariants\" value ", inv];
                    Abort[]
            ];
        (* result = sum over distinct traced values x (sum of the scalar coefficients of the structures giving it) 
            *)
        Do[
            If[fits[[i, 1]] =!= 0,
                With[{nv = norm[fits[[i, 1]] /. mrules]},
                    grp[nv[[2]]] = Lookup[grp, Key[nv[[2]]], 0] + nv[[1]] coefK[keys[[i]]]
                ]
            ]
            ,
            {i, Length[keys]}
        ];
        If[vb,
            Print["TraceCorrelator: ", Count[fits[[All, 1]], Except[0]], " nonzero structures, ", Length[
                grp], " distinct traced values; max fit residual ", Max[Pick[fits[[All, 2]], (# =!= 0)& /@ fits[[All,
                 1]]] /. {} -> {0}], "; ", Round[AbsoluteTime[] - t0], " s"]
        ];
        Total[KeyValueMap[#1 #2&, grp]]
    ];

End[];

EndPackage[];

tm["PART 1 loaded"];

(* ======================================================================================================
   PART 2.  Four-point axion correlator: S1 rule, trace, strip KN            (AxionFourier.nb, cell 1)

   corr2nd4pt.m = StringCode's < A1(1/eps) A2(0) A3(1) A4(z) > with the four flux-type axion bispinors.
   S1: alpha' -> 1 and der.der -> S[i,j].  There are no derivatives on the profiles at four points.
   ====================================================================================================== *)

corr2nd4pt = Get[sc <> "corr2nd4pt.m"];

corr2nd4ptS1 = corr2nd4pt //. {\[Alpha]p :> 1, dot[der[A1[__]], der[A2[__]]] :> S[1, 2], dot[der[A3[__
    ]], der[A4[__]]] :> S[3, 4], dot[der[A1[__]], der[A3[__]]] :> S[1, 3], dot[der[A2[__]], der[A4[__]]] 
    :> S[2, 4], dot[der[A1[__]], der[A4[__]]] :> S[1, 4], dot[der[A2[__]], der[A3[__]]] :> S[2, 3]};

corr2nd4ptTraced = TraceCorrelator[Expand[corr2nd4ptS1]];

(* StringCode's Koba-Nielsen factor, including its phase I^(-2 S23); divided out here *)

KNs = 1 / (I ^ (2 * S[2, 3]) * (1 - z) ^ ((1/2) * S[3, 4]) * (-z) ^ ((1/2) * S[2, 4]) * (1 - zbar) ^ 
    ((1/2) * S[3, 4]) * (-zbar) ^ ((1/2) * S[2, 4]) * (-1 + 1 / \[Epsilon]) ^ S[1, 3] * (-z + 1 / \[Epsilon]
    ) ^ ((1/2) * S[1, 4]) * (-zbar + 1 / \[Epsilon]) ^ ((1/2) * S[1, 4]) * (1 / \[Epsilon]) ^ S[1, 2]);

corr2nd4ptTracedPure = Expand[(1 / KNs) * corr2nd4ptTraced] /. (b_) ^ (e_) :> b ^ Expand[e];

(* CHECK against the draft, eqn:4pt0final (typed here from eqn:4ptRed):
   at eps -> 0, in paper variables, Pure = -256/(|z|^2|1-z|^2) C4fr  (the draft's C_{S^2} KN prefactor stripped) *)

sig = {4, 1, 3, 2};

Sp[a_, b_] :=
    Sp[b, a] /; a > b;(* paper S_ab, symmetric *)

map4 = {S[i_, i_] :> 0, S[i_, j_] :> 2 Sp[sig[[i]], sig[[j]]], \[Omega][k_] :> \[Omega]p[sig[[k]]], XK[
    j_] :> -\[Omega]p[sig[[j]]] pX[sig[[j]]], XA2 -> XAp, XS2 -> XSp};

C4fr = (2 - 3 (z + zbar) + 6 z zbar) Sp[1, 3] Sp[2, 4] + (6 - 3 (z + zbar) + 2 z zbar) Sp[1, 2] Sp[3,
     4] + (2 + z + zbar + 2 z zbar) Sp[1, 4] Sp[2, 3];

check["4pt trace vs draft eqn:4pt0final", Together[(Normal[Series[corr2nd4ptTracedPure, {\[Epsilon], 
    0, 0}]] /. map4) + 256 C4fr / (z zbar (1 - z) (1 - zbar))] === 0];

tm["PART 2 done"];

(* ======================================================================================================
   PART 3.  Corrected axions: Fourier integration by parts                  (AxionFourier.nb cell 2 + corrAxX0.wls)

   The O(1/R^2) correction of leg n (draft eqn:axionFS, eqn:axionFourierWeight):
        f_mu = (delta_{mu nu} - h^(2)_{mu nu}(X)/(2R^2)) d^nu ( e^{K_n.X} [1 - omega_n U_n(X)/R^2] ),
        U_n(X) = 1/2 X_a X^a + p_n.X (3/14 X_a X^a + 1/5 X_I X^I),     K_n = -omega_n p_n.
   Leg n is given an off-shell momentum Q: its profile is e^{Q.X}, so a polynomial P(X) in front of it acts as
   P(d/dQ) on the correlator, evaluated at Q = K_n.  The correlator depends on Q through
        KN(Q) e^{Q.x0}  x  Pure(Q),
   so d/dQ acting on it is, after pulling KN e^{Q.x0} to the left, the covariant derivative
        D_mu = d/dQ^mu + sum_{j != n} ell_{nj} K_{j mu} + 2 ell_y Q_mu + x0_mu ,
   with ell_{nj} the coefficient of S_{nj} in log KN, and ell_y = -log(1/eps) only for the leg at 1/eps
   (inversion factor (1/eps)^(-Q.Q)).
   The notebook version (AxionFourier.nb) is this code with the two pieces marked [x0] removed.
   ====================================================================================================== *)

SetAttributes[{PA, PS, dAx}, Orderless];(* PA, PS: AdS5/S5 projectors; dAx: 10d delta *)

sS[i_, j_] :=
    S @@ Sort[{i, j}];

(* log of the physical KN (draft eqn:KN, no I^(-2 S23) phase): log KN = Sum_{i<j} knC[{i,j}] S[i,j] *)

knC = <|{1, 2} -> -Log[1 / \[Epsilon]], {1, 3} -> -Log[-1 + 1 / \[Epsilon]], {1, 4} -> -(Log[-z + 1 /
     \[Epsilon]] + Log[-zbar + 1 / \[Epsilon]]) / 2, {2, 3} -> 0, {2, 4} -> -(Log[-z] + Log[-zbar]) / 2, 
    {3, 4} -> -(Log[1 - z] + Log[1 - zbar]) / 2|>;

axEll[n_] :=
    AssociationThread[DeleteCases[Range[4], n] -> (knC[Sort[{n, #}]]& /@ DeleteCases[Range[4], n])];

axElly[n_] :=
    If[n == 1,
        -Log[1 / \[Epsilon]]
        ,
        0
    ];

(* D_mu acting on G.  G depends on Q only through  QK[j] = Q.K_j,  QQ = Q.Q,  and explicit vec[q, nu] = Q_nu,
   so d/dQ^mu G = Sum_j dG/dQK[j] K_{j mu} + 2 dG/dQQ Q_mu + Sum_nu dG/dq_nu delta_{mu nu}  (chain rule). *)

axD[e_, mu_, n_, ell_, elly_] :=
    Module[{x = e /. vec[q, nu_] :> qv[nu], vs, others = DeleteCases[Range[4], n]},
        vs = Union[Cases[x, _qv, Infinity]];
        (
                Sum[D[x, QK[j]] vec[k[j], mu], {j, others}] + 2 D[x, QQ] vec[q, mu] + Total[(D[x, #] 
                    dAx[mu, #[[1]]])& /@ vs] +
                    x
                        (
                            Sum[ell[j] vec[k[j], mu], {j, others}] + 2 elly vec[q, mu] + vec[xA, mu] 
                                + vec[xS, mu](* [x0] *)
                        )
            ) /. qv[nu_] :> vec[q, nu]
    ];

(* set Q -> K_n and contract all indices.  K_j lie in AdS5, so PS kills them; xA in AdS5, xS in S5. *)

axContract[e_, n_] :=
    Expand[
        Expand[e /. {vec[q, m_] :> vec[k[n], m], QK[j_] :> sS[n, j], QQ :> S[n, n]}] //.
            {
                dAx[m_, m_] :> 10
                ,
                PA[m_, m_] :> 5
                ,
                PS[m_, m_] :> 5
                ,
                dAx[m_, a_] vec[v_, m_] :> vec[v, a]
                ,
                dAx[m_, a_] dAx[m_, b_] :> dAx[a, b]
                ,
                dAx[m_, a_] PA[m_, b_] :> PA[a, b]
                ,
                dAx[m_, a_] PS[m_, b_] :> PS[a, b]
                ,
                dAx[m_, a_] ^ 2 :> 10
                ,
                PA[m_, a_] ^ 2 :> 5
                ,
                PS[m_, a_] ^ 2 :> 5
                ,
                PA[m_, a_] PA[m_, b_] :> PA[a, b]
                ,
                PS[m_, a_] PS[m_, b_] :> PS[a, b]
                ,
                PA[m_, a_] PS[m_, b_] :> 0
                ,
                PA[m_, a_] vec[v : (k[_] | xA), m_] :> vec[v, a]
                ,
                PS[m_, a_] vec[v : (k[_] | xA), m_] :> 0
                ,
                PS[m_, a_] vec[xS, m_] :> vec[xS, a]
                ,
                PA[m_, a_] vec[xS, m_] :> 0
                ,(* [x0] *)
                vec[xA, m_] vec[k[j_], m_] :> XK[j]
                ,
                vec[xS, m_] vec[k[_], m_] :> 0
                ,
                vec[xA, m_] vec[xS, m_] :> 0
                ,(* [x0] *)
                vec[xA, m_] ^ 2 :> XA2
                ,
                vec[xS, m_] ^ 2 :> XS2
                ,(* [x0] *)
                vec[k[i_], m_] vec[k[j_], m_] :> sS[i, j]
                ,
                vec[k[i_], m_] ^ 2 :> sS[i, i]
            }
    ];

(* an operator is a list of {tensor T_{mu1..mur}, {mu1..mur}}; axApply returns T_{mu1..mur} D_mu1 ... D_mur G at Q = K_n *)

axApply[terms_List, G_, n_] :=
    Total[
        Function[t,
                axContract[t[[1]] Fold[axD[#1, #2, n, axEll[n], axElly[n]]&, G, Reverse[t[[2]]]], n]
            ] /@ terms
    ];

(* the U piece: -omega_n U_n(D) = -omega_n/2 D_a D_a + (K_n.D)(3/14 D_a D_a + 1/5 D_I D_I)     [p_n = -K_n/omega_n] *)

opU[n_] :=
    {{-(\[Omega][n] / 2) PA[\[Mu]1, \[Mu]2], {\[Mu]1, \[Mu]2}}, {vec[k[n], \[Mu]1] (3/14 PA[\[Mu]2, \[Mu]3
        ] + 1/5 PS[\[Mu]2, \[Mu]3]), {\[Mu]1, \[Mu]2, \[Mu]3}}};

(* the h piece: polarization -(1/2) h^(2)_{mu nu}(D) K_n^nu contracted with K_j (draft eqn:TTmetric, AdS block):
   -(1/2)[ -(1/7)(K_j.D)(K_n.D) + (K_n.K_j)(3/7 D_a D_a + 2/5 D_I D_I) ] *)

opH[n_, j_] :=
    {{-(1/2) (-(1/7) vec[k[j], \[Mu]1] vec[k[n], \[Mu]2] + sS[n, j] (3/7 PA[\[Mu]1, \[Mu]2] + 2/5 PS[
        \[Mu]1, \[Mu]2])), {\[Mu]1, \[Mu]2}}};

(* U piece: polarization of leg n = its momentum Q, so S[n,j] -> Q.K_j in Pure, then act with opU *)

corrAxU[pure_, n_] :=
    axApply[
        opU[n]
        ,
        pure /.
            S[a_, b_] /; MemberQ[{a, b}, n] :>
                QK[
                    If[a === n,
                        b
                        ,
                        a
                    ]
                ]
        ,
        n
    ];

(* h piece: Pure is linear in the polarization e_n of leg n, entering only as S[n,j] = e_n.K_j;
   replace e_n by -(1/2) h K_n, i.e. dPure/dS[n,j] times opH acting on 1 (only KN e^{Q.x0} is differentiated) *)

corrAxH[pure_, n_] :=
    Sum[Coefficient[pure, sS[n, j]] axApply[opH[n, j], 1, n], {j, DeleteCases[Range[4], n]}];

(* eps -> 0 at fixed z, keeping log(eps) *)

axEps0[e_] :=
    Expand[(e /. {Log[1 / \[Epsilon]] :> -LogEps, Log[-1 + 1 / \[Epsilon]] :> Log[1 - \[Epsilon]] - LogEps,
         Log[-z + 1 / \[Epsilon]] :> Log[1 - z \[Epsilon]] - LogEps, Log[-zbar + 1 / \[Epsilon]] :> Log[1 - zbar
         \[Epsilon]] - LogEps}) /. \[Epsilon] -> 0] /. LogEps -> Log[\[Epsilon]];

corrAx4ptX0U = AssociationMap[corrAxU[corr2nd4ptTracedPure, #]&, Range[4]];

corrAx4ptX0H = AssociationMap[corrAxH[corr2nd4ptTracedPure, #]&, Range[4]];

corrAx4ptX0Eps0 = AssociationMap[axEps0[corrAx4ptX0U[#] + corrAx4ptX0H[#]]&, Range[4]];

corrAx4ptX0FreeEpsilon = AssociationThread[Range[4], Expand[corrAx4ptX0Eps0[#] /. Log[\[Epsilon]] -> 
    0]& /@ Range[4]];

x0to0 = {XK[_] -> 0, XA2 -> 0, XS2 -> 0};

check["no leftover tensors", Union[Cases[Values[corrAx4ptX0U] ~ Join ~ Values[corrAx4ptX0H], (vec | PA
     | PS | dAx)[__], Infinity]] === {}];

check["x0 -> 0 equals the notebook files corrAx4ptU.m, corrAx4ptH.m", {Table[Expand[(corrAx4ptX0U[n] 
    /. x0to0) - Get[sc <> "corrAx4ptU.m"][n]] === 0, {n, 4}], Table[Expand[(corrAx4ptX0H[n] /. x0to0) - Get[
    sc <> "corrAx4ptH.m"][n]] === 0, {n, 4}]}];

check["equals stored corrAx4ptX0FreeEpsilon.m", Table[Expand[corrAx4ptX0FreeEpsilon[n] - Get[sc <> "corrAx4ptX0FreeEpsilon.m"
    ][n]] === 0, {n, 4}]];

(* all log(eps) dependence is the zero-mode translation x0 -> x0 + K_1 log(eps) (leg 1 at 1/eps uncorrected, so n = 2..4) *)

shiftK1 = {XK[j_] :> XK[j] + sS[1, j] LE, XA2 -> XA2 + 2 XK[1] LE + S[1, 1] LE^2};

check["translation identity, legs 2-4", Table[Expand[(corrAx4ptX0Eps0[n] /. Log[\[Epsilon]] -> LE) - 
    (corrAx4ptX0FreeEpsilon[n] /. shiftK1) /. S[1, 1] -> 0] === 0, {n, 2, 4}]];

(* against the draft eqn:4ptCorrected1-4 + 1X-4X: see PART 7 (map4); verified numerically 2026-12-17, file/draft = -1 *)

tm["PART 3 done"];

(* ======================================================================================================
   PART 4.  Five-point metric correlator: S1/S2 rules, trace, strip KN     (4ptSFTAdSCorrelators.nb, "2nd order")

   corr2nd5pt.m = < A1(1/eps) A2(0) A3(1) A4(z) H(w) > with the metric insertion gravitonIntZero[H, mu1, mu2, w].
   S1: der.der -> dot[ki,kj] / dot[ki,q];  H is transverse and traceless, so ProfileX[H[a,b], ders] with a or b among
       the derivative indices, and H[a,a], are set to 0.
   S2: every Taylor derivative of a profile becomes a momentum:  d_m A_i -> I k_i[m],  d_m H -> I q[m]
       (so H is in the Fourier form H e^{I q.X}; its X^2 dependence is restored by IBP34 in PART 5).
   The two cells below are the notebook's; corr2nd5ptS2.m is the stored result of S2, which we start from.
   ====================================================================================================== *)

(*  corr2nd5ptS1 = corr2nd5pt //. {\[Alpha]p :> 1, dot[der[A1[__]], der[A2[__]]] :> dot[k1, k2], dot[der[A3[__]], der[A4[__]]] :> dot[k3, k4],
       dot[der[A1[__]], der[A3[__]]] :> dot[k1, k3], dot[der[A2[__]], der[A4[__]]] :> dot[k2, k4], dot[der[A1[__]], der[A4[__]]] :> dot[k1, k4],
       dot[der[A2[__]], der[A3[__]]] :> dot[k2, k3], dot[der[A1[__]], der[H[__]]] :> dot[k1, q], dot[der[A2[__]], der[H[__]]] :> dot[k2, q],
       dot[der[A3[__]], der[H[__]]] :> dot[k3, q], dot[der[A4[__]], der[H[__]]] :> dot[k4, q],
       ProfileX[H[a_, b_], ders_List, z_, zbar_] :> 0 /; IntersectingQ[ders, {a, b}], ProfileX[H[a_, a_], ders_List, z_, zbar_] :> 0};
    corr2nd5ptS2 = Expand[corr2nd5ptS1 //. {
       ProfileX[A1[a_, b_], list_List, z_, zbar_] :> ProfileX[A1[a, b], {}, z, zbar]*Product[I*k1[list[[i]]], {i, 1, Length[list]}],
       ProfileX[A2[a_, b_], list_List, z_, zbar_] :> ProfileX[A2[a, b], {}, z, zbar]*Product[I*k2[list[[i]]], {i, 1, Length[list]}],
       ProfileX[A3[a_, b_], list_List, z_, zbar_] :> ProfileX[A3[a, b], {}, z, zbar]*Product[I*k3[list[[i]]], {i, 1, Length[list]}],
       ProfileX[A4[a_, b_], list_List, z_, zbar_] :> ProfileX[A4[a, b], {}, z, zbar]*Product[I*k4[list[[i]]], {i, 1, Length[list]}],
       ProfileX[H[a_, b_], list_List, z_, zbar_] :> ProfileX[H[a, b], {}, z, zbar]*Product[I*q[list[[i]]], {i, 1, Length[list]}]}]   *)

(* KN in dot form, with StringCode's phase; only the q-free part is stripped: the q-dependent factors
   |w - z_i|^(k_i.q) stay, because the q-derivatives of PART 5 act on them (they produce the log|w - z_i|^2). *)

KNdot = 1 / (I ^ (2 * dot[k2, k3]) * (1 - z) ^ ((1/2) * dot[k3, k4]) * (-z) ^ ((1/2) * dot[k2, k4]) *
     (1 - zbar) ^ ((1/2) * dot[k3, k4]) * (-zbar) ^ ((1/2) * dot[k2, k4]) * (-1 + 1 / \[Epsilon]) ^ dot[k1,
     k3] * (-z + 1 / \[Epsilon]) ^ ((1/2) * dot[k1, k4]) * (-zbar + 1 / \[Epsilon]) ^ ((1/2) * dot[k1, k4
    ]) * (1 / \[Epsilon]) ^ dot[k1, k2]);

If[run5ptTrace,
(* the "S" invariants: k_i.k_j -> -S[i,j], no momentum conservation.  This step (run5S.wls) was missing from
    
   disk; regenerated 2026-12-17 and identical to the stored file. *)
    corr2nd5ptTracedS = TraceCorrelator[Expand[Get[sc <> "corr2nd5ptS2.m"]], "Invariants" -> "S"];
    corr2nd5ptTracedPureS = Expand[corr2nd5ptTracedS / KNdot] /. (b_) ^ (e_) :> b ^ Expand[e];
    check["5pt trace equals stored corr2nd5ptTracedPureS.m", Expand[corr2nd5ptTracedPureS - Get[sc <>
         "corr2nd5ptTracedPureS.m"]] === 0]
    ,
    corr2nd5ptTracedPureS = Get[sc <> "corr2nd5ptTracedPureS.m"]
];

tm["PART 4 done (" <> ToString[Length[corr2nd5ptTracedPureS]] <> " terms)"];

(* ======================================================================================================
   PART 5.  Five-point metric: Fourier integration by parts "IBP34"        (notebook "Regularization" + ibp34X0.wls + fixSign.wls)

   The metric profile is quadratic (draft eqn:TTmetric):  h^(2)_ab(X) = prof34[a,b,c,d] X_c X_d.
   With H e^{I q.X} in the correlator,  X_c X_d e^{I q.X} = -d_{q_c} d_{q_d} e^{I q.X}, so
        < ... h^(2)_ab(X) > = prof34[a,b,c,d] ( -d_{q_c} d_{q_d} < ... H_ab e^{I q.X} > )|_{q=0}.
   With the zero mode, X = x0 + (oscillators) gives an extra e^{I q.x0}:  -d_q d_q -> -(d_q + I x0)(d_q + I x0).
   The notebook version is this with the pieces marked [x0] removed and mandK -> s, t, -s-t (momentum conservation).
   ====================================================================================================== *)

qAtZero[e_] :=
    e /. {dot[_, q] -> 0, q[_] -> 0};

SetAttributes[{PA, PS}, Orderless];

kfix = s_Symbol /; StringMatchQ[SymbolName[s], "k" ~~ DigitCharacter] :> k[ToExpression[StringDrop[SymbolName[
    s], 1]]];(* k3 -> k[3] *)

(* contracted pairs of leg momenta: k_i.k_j -> -S[i,j]  (notebook: s, t, -s-t) *)

mandK[i_, j_] :=
    If[i == j,
        0
        ,
        -S @@ Sort[{i, j}]
    ];

(* h^(2)_ab = prof34[a,b,c,d] X_c X_d, both AdS5 and S5 blocks of eqn:TTmetric, symmetrized in c,d *)

prof34[a_, b_, c_, d_] :=
    ((-14 ^ (-1)) * (PA[a, c] * PA[b, d] + PA[a, d] * PA[b, c]) + PA[a, b] * ((3/7) * PA[c, d] + (2/5
        ) * PS[c, d]) + (1/14) * (PS[a, c] * PS[b, d] + PS[a, d] * PS[b, c]) - PS[a, b] * ((3/7) * PS[c, d] +
         (2/5) * PA[c, d])) / RAdS^2;

(* contract dummy indices (plain Symbols); PS kills leg momenta (they are in AdS5) *)

contract34[e_] :=
    Expand[e] //. {PA[r_Symbol, r_Symbol] :> 5, PS[r_Symbol, r_Symbol] :> 5, PA[r_Symbol, x_] * PA[r_Symbol,
         y_] :> PA[x, y], PS[r_Symbol, x_] * PS[r_Symbol, y_] :> PS[x, y], PA[r_Symbol, x_] * PS[r_Symbol, y_
        ] :> 0, PA[r_Symbol, x_] ^ 2 :> PA[x, x], PS[r_Symbol, x_] ^ 2 :> PS[x, x]} /. {PS[k[_], _] :> 0, PA[
        k[i_], k[j_]] :> mandK[i, j]};

(* [x0] x0 is written xz[0] (not a Symbol, so the dummy rules above skip it).  x0.k_j = -I x0.K_j = -I XK[j] *)

contract34x[e_] :=
    Expand[contract34[e] /. {PA[xz[0], k[j_]] :> -I XK[j], PA[xz[0], xz[0]] :> XA2, PS[xz[0], xz[0]] 
        :> XS2}];

(* d/dq_mu on a function of dot[a,q] and q[y]:  d dot[a,q] = sg vec[a,mu],  d q[y] = vec[y,mu]
   (notebook qD = this with sg = +1; sg = -1 was run only as a diagnostic) *)

qDs[e_, mu_, sg_] :=
    Module[{x = e /. {dot[a_, q] :> kq[a], q[y_] :> qv[y]}, vs},
        vs = Union[Cases[x, _kq | _qv, Infinity]];
        Total[(D[x, #1] * (#1 /. {kq[a_] :> sg vec[a, mu], qv[y_] :> vec[y, mu]})&) /@ vs] /. {kq[a_]
             :> dot[a, q], qv[y_] :> q[y]}
    ];

qDx[e_, mu_, sg_] :=
    qDs[e, mu, sg] + I vec[xz[0], mu] e;(* [x0] *)

(* one term:  rest x ProfileX[H[a,b]]  ->  prof34[a,b,mu,nu] ( -(d_mu + I x0_mu)(d_nu + I x0_nu) rest )|_{q=0} *)

via34x[t_, sg_] :=
    Module[{fs = List @@ t, ab, rest, r},
        ab = FirstCase[fs, ProfileX[H[x_, y_], {}, 0, 0] :> {x, y}];
        rest = Times @@ DeleteCases[fs, ProfileX[H[__], __]];
        r = Expand[-qAtZero[qDx[qDx[rest, \[Mu], sg], \[Nu], sg]] /. vec[a_, b_] :> vec[a /. kfix, b]
            ];
        contract34x[r /. vec[X_, \[Mu]] * vec[Y_, \[Nu]] :> prof34[ab[[1]], ab[[2]], X, Y]]
    ];

If[run5ptIBP,
    ibp[1] = Total[via34x[#, 1]& /@ List @@ corr2nd5ptTracedPureS] /. RAdS -> 1;
    check["no leftover tensors", Union[Cases[ibp[1], _PA | _PS | _vec | _dot | _q | _ProfileX | _xz, 
        Infinity]] === {}];
    check["x0 -> 0 equals stored corr2nd5ptIBP34S.m", Expand[(ibp[1] /. x0to0) - Get[sc <> "corr2nd5ptIBP34S.m"
        ]] === 0];
    (* fixSign.wls: the stored file is built with D = d_q - I x0, i.e. XK -> -XK (XA2, XS2 are even) 
        *)
    corr2nd5ptIBP34X0 = Expand[ibp[1] /. XK[j_] :> -XK[j]];
    check["equals stored corr2nd5ptIBP34X0.m", Expand[corr2nd5ptIBP34X0 - Get[sc <> "corr2nd5ptIBP34X0.m"
        ]] === 0];
    tm["PART 5 done"]
];

(* ======================================================================================================
   PART 6.  Five-point metric: eps -> 0 split                                  (split5.wls)
   Same steps as the original save.wls:  Log[1/eps] -> -Log[eps] (= -LE), Log[1/eps - w] -> -LE + Log[1 - eps w], ...,
   series of every eps-dependent factor to eps^0 (negative powers must cancel), coefficients of LE^0,1,2, Apart.
   ====================================================================================================== *)

If[run5ptIBP && run5ptSplit,
    logR = {Log[1 / \[Epsilon]] -> -LE, Log[-w + \[Epsilon] ^ (-1)] -> -LE + Log[1 - \[Epsilon] w], Log[
        -wbar + \[Epsilon] ^ (-1)] -> -LE + Log[1 - \[Epsilon] wbar], Log[-1 + \[Epsilon] ^ (-1)] -> -LE + Log[
        1 - \[Epsilon]]};
    facs[x_] :=
        If[Head[x] === Times,
            List @@ x
            ,
            {x}
        ];
    terms = List @@ Expand[corr2nd5ptIBP34X0 /. logR];
    ep = Times @@ Select[facs[#], !FreeQ[#, \[Epsilon]]&]& /@ terms;
    epU = Union[ep];
    e0 = Association[# -> Normal[Series[#, {\[Epsilon], 0, 0}]]& /@ epU];
    tot = Expand[Total[MapThread[(#1 / #2) e0[#2]&, {terms, ep}]]];
    pw = Union[Cases[tot, \[Epsilon]^p_. :> p, {0, Infinity}]];
    check["negative eps powers cancel", And @@ (Together[Coefficient[tot, \[Epsilon], #]] === 0& /@ Select[
        pw, # < 0&])];
    tot0 = Coefficient[tot, \[Epsilon], 0] /. \[Epsilon] -> 0;
    cf = Table[Together[Coefficient[tot0, LE, n]], {n, 0, 2}];
    freeEpsilonX0 = Apart[cf[[1]]]; (* the eps^0, log(eps)-free part *)
    onlyEpsilonX0 = Expand[Log[\[Epsilon]] Apart[cf[[2]]]] + Expand[Log[\[Epsilon]] ^ 2 Apart[cf[[3]]
        ]];
    check["equals stored freeEpsilonX0.m", Together[freeEpsilonX0 - Get[sc <> "freeEpsilonX0.m"]] ===
         0];
    check["x0 -> 0 equals stored freeEpsilonS.m", Together[(freeEpsilonX0 /. x0to0) - Get[sc <> "freeEpsilonS.m"
        ]] === 0];
    (* the log(eps) terms are the translation x0 -> x0 + K_1 log(eps), checked at a rational point *)
        
    pq = {z -> 3/10 + 2 I / 7, zbar -> 3/10 - 2 I / 7, w -> -2/9 + 5 I / 11, wbar -> -2/9 - 5 I / 11,
         S[1, 2] -> 13/17, S[1, 3] -> -5/19, S[1, 4] -> 7/23, S[2, 3] -> 11/29, S[2, 4] -> -3/31, S[3, 4] -> 
        17/37};
    sh = {XK[j_] :> XK[j] + (S[1, j] /. S[1, 1] -> 0) Log[\[Epsilon]], XA2 -> XA2 + 2 XK[1] Log[\[Epsilon]
        ]};
    check["translation identity", Expand[((freeEpsilonX0 + onlyEpsilonX0) - (freeEpsilonX0 /. sh)) /.
         pq] === 0];
    tm["PART 6 done"]
];

(* ======================================================================================================
   PART 7.  Dictionary to the paper (draft App E), with sigma = {4,1,3,2}, Sp[a,b] = paper S_ab, pX[a] = p_a.x0

                       4pt corrected axions            5pt metric (S-mode files)
     S[i,j]            +2 Sp[sigma_i, sigma_j]         -2 Sp[sigma_i, sigma_j]
     XK[j]             -omega_{sigma_j} pX[sigma_j]    +omega_{sigma_j} pX[sigma_j]
     XA2, XS2          +x0a x0^a, +x0I x0^I            -x0a x0^a, -x0I x0^I

   Why the 5pt column differs: in PART 5 a contracted pair of leg momenta k_i.k_j is written -S[i,j], while the
   momenta are derivative eigenvalues K = I k, so the 5pt files are the 4pt variables with K -> I K, x0 -> I x0.
   Both columns turn the translation identities of PARTS 3 and 6 into the same physical shift x0 -> x0 + K_1 log(eps).

   Comparison with the draft as typed (2026-12-17, 5 random exact points, no momentum conservation):
     corr2nd4ptTracedPure (eps -> 0)          vs eqn:4pt0final                                   ratio -1
     corrAx4ptX0FreeEpsilon[n], n = 1..4      vs eqn:4ptCorrected{sigma_n} + eqn:4ptCorrected{sigma_n}X   ratio -1
     freeEpsilonX0                            vs eqn:5ptFinalSnoMC + eqn:5ptMetricBeforeX        ratio -1/4
   (the ratios are the C_{S^2} KN prefactors of the displays; KN -> 1, C_{S^2} -> 1)
   ====================================================================================================== *)

map5 = {S[i_, j_] :> -2 Sp[sig[[i]], sig[[j]]], XK[j_] :> \[Omega]p[sig[[j]]] pX[sig[[j]]], XA2 -> -XAp,
     XS2 -> -XSp};

tm["all done"];