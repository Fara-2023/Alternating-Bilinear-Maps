if IsBoundGlobal("OnBreak") and IsReadOnlyGlobal("OnBreak") then MakeReadWriteGlobal("OnBreak"); fi;
OnBreak := function() Print("GAP_BREAK_LOOP\n"); FORCE_QUIT_GAP(3); end;
#############################################################################
# nb_lib.g -- shared GAP code for the notebook "Class two exponent-p groups and Lie algebras"
# Everything printed as  ROW|<table>|key=value|key=value ...  is read back by the notebook.
#############################################################################
SizeScreen([100000, 24]);
LoadPackage("autpgrp");
LoadPackage("hap");
LoadPackage("smallgrp");
CosetTableDefaultMaxLimit := 40000000;

# ------------------------------------------------------------------ output helpers
Row := function(table, kv)
  local x;
  Print("ROW|", table);
  for x in kv do Print("|", x[1], "=", x[2]); od;
  Print("\n");
end;
Flag := function(b) if b then return "OK"; else return "FAIL"; fi; end;

# ------------------------------------------------------------------ small helpers
LogP := function(p, N) return Length(FactorsInt(N)); end;
IsElemAb := function(H, p) return IsAbelian(H) and (Size(H) = 1 or Exponent(H) = p); end;
PairIndex := function(d, i, j)       # position of the pair (i<j) in lexicographic order
  local idx, a, b;
  idx := 0;
  for a in [1..d-1] do for b in [a+1..d] do
    idx := idx + 1;
    if a = i and b = j then return idx; fi;
  od; od;
  return fail;
end;
NonResidue := function(p) local t; t := 2; while Legendre(t, p) <> -1 do t := t + 1; od; return t; end;
VecOf := function(p, d, pairs)       # pairs = list of [coef, i, j]: the alternating form  sum coef e_i ^ e_j
  local v, x, F;
  F := GF(p); v := List([1..d*(d-1)/2], i -> Zero(F));
  for x in pairs do v[PairIndex(d, x[2], x[3])] := x[1] * One(F); od;
  return v;
end;

# ------------------------------------------------------------------ the group G_B and the Lie algebra L_B built from m forms S
# S = list of m vectors of length d(d-1)/2:   [x_j,x_i] = prod_k z_k^{S[k][pair(i,j)]}   (exponent p, class 2)
MakeGroup := function(p, d, S)
  local m, n, F, coll, i, j, k, w, idx, e;
  m := Length(S); n := d + m;
  F := FreeGroup(n);
  coll := SingleCollector(F, List([1..n], i -> p));
  for i in [1..d-1] do for j in [i+1..d] do
    idx := PairIndex(d, i, j);
    w := F.(j);
    for k in [1..m] do
      e := IntFFE(S[k][idx]);
      if e <> 0 then w := w * F.(d+k)^e; fi;
    od;
    SetConjugate(coll, j, i, w);
  od; od;
  return GroupByRws(coll);
end;
# plain structure-constant record  (basis x_1..x_d, z_1..z_m)
LieFromForms := function(p, d, S)
  local m, n, F, brk, i, j, k, v, idx;
  m := Length(S); n := d + m; F := GF(p);
  brk := List([1..n], i -> List([1..n], j -> List([1..n], k -> Zero(F))));
  for i in [1..d-1] do for j in [i+1..d] do
    idx := PairIndex(d, i, j);
    v := List([1..n], k -> Zero(F));
    for k in [1..m] do v[d+k] := S[k][idx]; od;
    brk[i][j] := v; brk[j][i] := -v;
  od; od;
  return rec(d := d, m := m, n := n, brk := brk, p := p);
end;
# Lie algebra data of a class-two exponent-p group G, in the basis (lifts of minimal generators, pcgs of G')
LieFromGroup := function(G, p)
  local gens, d, D, pc, m, n, F, brk, i, j, c, ex, v;
  gens := MinimalGeneratingSet(G);
  d := Length(gens); D := DerivedSubgroup(G); pc := Pcgs(D); m := Length(pc); n := d + m; F := GF(p);
  brk := List([1..n], i -> List([1..n], j -> List([1..n], k -> Zero(F))));
  for i in [1..d-1] do for j in [i+1..d] do
    c := Comm(gens[i], gens[j]);
    ex := ExponentsOfPcElement(pc, c);
    v := List([1..n], k -> Zero(F));
    v{[d+1..d+m]} := ex * One(F);
    brk[i][j] := v; brk[j][i] := -v;
  od; od;
  return rec(d := d, m := m, n := n, brk := brk, p := p, gens := gens, pc := pc);
end;
FormsOfLie := function(L)             # back to the list of m forms
  local d, m, pairs;
  d := L.d; m := L.m; pairs := Combinations([1..d], 2);
  return List([1..m], k -> List(pairs, pr -> L.brk[pr[1]][pr[2]][d + k]));
end;
# GAP library Lie algebra (LieAlgebraByStructureConstants) from the same data
MakeLieAlg := function(L)
  local F, T, i, j, k, c;
  F := GF(L.p);
  T := EmptySCTable(L.n, Zero(F), "antisymmetric");
  for i in [1..L.n-1] do for j in [i+1..L.n] do
    c := [];
    for k in [1..L.n] do if L.brk[i][j][k] <> Zero(F) then Append(c, [L.brk[i][j][k], k]); fi; od;
    if c <> [] then SetEntrySCTable(T, i, j, c); fi;
  od; od;
  return LieAlgebraByStructureConstants(F, T);
end;
# readable brackets:  [x1,x2]=z1+2*z2 ...   (coefficients in -(p-1)/2..(p-1)/2)
BracketString := function(L)
  local d, m, p, s, i, j, k, c, parts, e, first;
  d := L.d; m := L.m; p := L.p; s := "";
  for i in [1..d-1] do for j in [i+1..d] do
    parts := "";
    for k in [1..m] do
      e := IntFFE(L.brk[i][j][d + k]);
      if e > p/2 then e := e - p; fi;
      if e <> 0 then
        if parts <> "" and e > 0 then Append(parts, "+"); fi;
        if e = 1 then Append(parts, Concatenation("z", String(k)));
        elif e = -1 then Append(parts, Concatenation("-z", String(k)));
        else Append(parts, Concatenation(String(e), "*z", String(k))); fi;
      fi;
    od;
    if parts <> "" then
      if s <> "" then Append(s, ", "); fi;
      Append(s, Concatenation("[x", String(i), ",x", String(j), "]=", parts));
    fi;
  od; od;
  if s = "" then s := "abelian"; fi;
  return s;
end;

# ------------------------------------------------------------------ Lie side, own Chevalley-Eilenberg code
LieInvariants := function(L)
  local n, p, F, pairs, triples, pidx, np, D3, a, b, c, row, t, r3, r2, D2, Zbasis, Fn, rows, bb, wv, z, rk, wedgeVec, res, addTerm;
  n := L.n; p := L.p; F := GF(p);
  pairs := Combinations([1..n], 2); np := Length(pairs);
  pidx := function(a, b) return Position(pairs, [a, b]); end;
  wedgeVec := function(k, c)
    local v; v := List([1..np], x -> Zero(F));
    if k < c then v[pidx(k, c)] := One(F); elif k > c then v[pidx(c, k)] := -One(F); fi;
    return v;
  end;
  addTerm := function(u, c)
    local v, k; v := List([1..np], x -> Zero(F));
    for k in [1..n] do if u[k] <> Zero(F) then v := v + u[k] * wedgeVec(k, c); fi; od;
    return v;
  end;
  triples := Combinations([1..n], 3); D3 := [];
  for t in triples do
    a := t[1]; b := t[2]; c := t[3];
    row := addTerm(L.brk[a][b], c) - addTerm(L.brk[a][c], b) + addTerm(L.brk[b][c], a);
    Add(D3, row);
  od;
  r3 := RankMat(D3);
  D2 := List(pairs, pr -> L.brk[pr[1]][pr[2]]); r2 := RankMat(D2);
  res := rec(n := n, m := r2, wedge := np - r3, M := np - r2 - r3);
  Zbasis := NullspaceMat(List([1..n], a -> Concatenation(L.brk[a])));
  Fn := NullspaceMat(TransposedMat(D3));
  if Length(Zbasis) = 0 then res.Z := 0; res.Zwedge := 0; res.capable := true; return res; fi;
  rows := [];
  for z in Zbasis do
    row := [];
    for bb in [1..n] do
      wv := addTerm(z, bb);
      if Length(Fn) > 0 then Append(row, List(Fn, f -> f * wv)); fi;
    od;
    Add(rows, row);
  od;
  if Length(rows[1]) = 0 then rk := 0; else rk := RankMat(rows); fi;
  res.Z := Length(Zbasis); res.Zwedge := Length(Zbasis) - rk; res.capable := (res.Zwedge = 0);
  return res;
end;
# ------------------------------------------------------------------ Lie side, GAP/HAP library functions
#   LieAlgebraByStructureConstants (GAP library), LieExteriorSquare and LieEpiCentre (HAP)
HapLieAlg := function(A)
  local ext, w, der, ep;
  ext := LieExteriorSquare(A);
  w := Dimension(Source(ext.homomorphism));
  der := Dimension(LieDerivedSubalgebra(A));
  ep := Dimension(LieEpiCentre(A));
  return rec(wedge := w, M := w - der, epi := ep, capable := (ep = 0), centre := Dimension(LieCentre(A)), nilpotent := IsLieNilpotent(A));
end;
HapLie := function(L)
  return HapLieAlg(MakeLieAlg(L));
end;

# ------------------------------------------------------------------ group side (HAP): tensor and exterior squares
GroupSide := function(G, p)
  local D, m, n, d, T, TG, nab, ext, K, r;
  n := LogP(p, Size(G)); D := DerivedSubgroup(G); m := LogP(p, Size(D)); d := n - m;
  T := NonabelianTensorSquare(G);
  TG := Source(T.homomorphism);
  nab := Subgroup(TG, List(Elements(G), g -> T.pairing(g, g)));
  ext := FactorGroup(TG, nab);
  K := Kernel(T.homomorphism);
  return rec(n := n, m := m, d := d, wedge := LogP(p, Size(ext)), tensor := LogP(p, Size(TG)), J2 := LogP(p, Size(K)),
             nabla := LogP(p, Size(nab)),
             elem := IsElemAb(ext, p) and IsElemAb(TG, p) and IsElemAb(K, p),
             capable := (Size(EpiCentre(G)) = 1),
             special := (Size(Centre(G)) = Size(D)), Z := LogP(p, Size(Centre(G))));
end;

# ------------------------------------------------------------------ propositions 5.6, 5.8, 5.9 of the paper
# returns list of failure messages; r = dim M(G); gs = record from GroupSide; capable/special as booleans
CheckProps := function(n, m, d, r, wedge, tensor, J2, capable, special)
  local msgs, k, pred;
  msgs := [];
  if wedge <> r + m then Add(msgs, "P5.6 wedge"); fi;
  if tensor <> r + m + Binomial(d + 1, 2) then Add(msgs, "P5.6 tensor"); fi;
  if J2 <> r + Binomial(d + 1, 2) then Add(msgs, "P5.6 J2"); fi;
  if m = 2 then
    if capable and special then
      if n = 5 then pred := [6, 8, 14, 12]; elif n = 6 then pred := [8, 10, 20, 18]; elif n = 7 then pred := [9, 11, 26, 24]; else pred := fail; fi;
      if pred = fail or [r, wedge, tensor, J2] <> pred then Add(msgs, "P5.8"); fi;
    elif not capable then
      k := (n - 3) * (n - 2) / 2;
      if not ([r, wedge, tensor, J2] = [k - 2, k, (n - 2)^2, (n - 2)^2 - 2] or [r, wedge, tensor, J2] = [k, k + 2, n^2 - 4*n + 6, (n - 2)^2]) then Add(msgs, "P5.9"); fi;
    fi;
  fi;
  return msgs;
end;

# ------------------------------------------------------------------ names used in the paper
# Each entry: key, group name, Lie algebra name, d, m, forms of the GROUP presentation (Lemma sp), forms of the LIE table (Lemma he)
NamedTypes := function(p)
  local t, e;
  t := NonResidue(p);
  e := function(d, l) return VecOf(p, d, l); end;
  return [
   rec(key := "E1", gname := "E1 = extraspecial p^(1+2), exponent p", lname := "H(1) (3-dim Heisenberg)", dbname := "N3_2 (not in LieAlgDB: dim<5)", d := 2, m := 1,
       Sg := [e(2, [[1,1,2]])], Sl := [e(2, [[1,1,2]])]),
   rec(key := "E2", gname := "E2 = extraspecial p^(1+4), exponent p", lname := "H(2)", dbname := "N5_4", d := 4, m := 1,
       Sg := [e(4, [[1,1,2],[1,3,4]])], Sl := [e(4, [[1,1,2],[1,3,4]])]),
   rec(key := "G1", gname := "G1 = Phi_4(15)", lname := "L_{5,8}", dbname := "N5_8", d := 3, m := 2,
       Sg := [e(3, [[1,1,2]]), e(3, [[1,1,3]])], Sl := [e(3, [[1,1,2]]), e(3, [[1,1,3]])]),
   rec(key := "G2", gname := "G2 = Phi_12(16) = E1 x E1", lname := "L_{6,22}(1) = H(1)+H(1)", dbname := "N6_22(1)", d := 4, m := 2,
       Sg := [e(4, [[1,1,2]]), e(4, [[1,3,4]])], Sl := [e(4, [[1,1,2],[1,3,4]]), e(4, [[1,1,3],[1,2,4]])]),
   rec(key := "G3", gname := "G3 = Phi_13(16)", lname := "L_{6,22}(0)", dbname := "N6_22(0)", d := 4, m := 2,
       Sg := [e(4, [[1,1,3],[1,2,4]]), e(4, [[1,1,4]])], Sl := [e(4, [[1,1,2],[1,3,4]]), e(4, [[1,1,3]])]),
   rec(key := "G4", gname := Concatenation("G4 = Phi_15(16), t=", String(t)), lname := Concatenation("L_{6,22}(t), t=", String(t)), dbname := "N6_22(t)", d := 4, m := 2,
       Sg := [e(4, [[1,1,3],[1,2,4]]), e(4, [[1,1,4],[t,2,3]])], Sl := [e(4, [[1,1,2],[1,3,4]]), e(4, [[1,1,3],[t,2,4]])]),
   rec(key := "G5", gname := "G5 = T (order p^7)", lname := "L_1", dbname := "(dim 7: not in LieAlgDB nilpotent identification)", d := 5, m := 2,
       Sg := [e(5, [[1,1,2],[1,3,4]]), e(5, [[1,2,3],[1,4,5]])], Sl := [e(5, [[1,1,2],[1,3,4]]), e(5, [[1,1,5],[1,2,3]])]),
   rec(key := "F3", gname := "free class-2 exp-p group on 3 generators", lname := "L_{6,26} (free 2-step nilpotent, 3 gens)", dbname := "N6_26", d := 3, m := 3,
       Sg := [e(3, [[1,1,2]]), e(3, [[1,1,3]]), e(3, [[1,2,3]])], Sl := [e(3, [[1,1,2]]), e(3, [[1,1,3]]), e(3, [[1,2,3]])])
  ];
end;
# radical of the forms (vectors u of U with B_k(u,.) = 0 for all k) and the reduced forms on a complement
ReduceForms := function(p, d, S)
  local F, m, k, i, j, Bm, rad, steinitz, comp, newS, c1, c2, v, r;
  F := GF(p); m := Length(S);
  Bm := List([1..m], k -> NullMat(d, d, F));
  for k in [1..m] do for i in [1..d-1] do for j in [i+1..d] do
    Bm[k][i][j] := S[k][PairIndex(d, i, j)]; Bm[k][j][i] := -S[k][PairIndex(d, i, j)];
  od; od; od;
  rad := NullspaceMat(TransposedMat(Concatenation(List(Bm, TransposedMat))));
  r := Length(rad);
  if r = 0 then return rec(d := d, m := m, S := S, k := 0); fi;
  steinitz := BaseSteinitzVectors(IdentityMat(d, F), rad);
  comp := steinitz.factorspace;
  newS := List([1..m], k -> []);
  for c1 in [1..Length(comp)-1] do for c2 in [c1+1..Length(comp)] do
    for k in [1..m] do Add(newS[k], comp[c1] * Bm[k] * comp[c2]); od;
  od; od;
  return rec(d := d - r, m := m, S := newS, k := r);
end;

# ------------------------------------------------------------------ SmallGroups library
OrderAvailable := function(p, n)
  if SmallGroupsAvailable(p^n) then return NrSmallGroups(p^n); else return fail; fi;
end;
SMALLIDS := rec();
SmallIdsExpP := function(p, n)       # ids of SmallGroup(p^n,i) with exponent p and class 2
  local key, N, ids, i, G;
  key := Concatenation(String(p), "_", String(n));
  if IsBound(SMALLIDS.(key)) then return SMALLIDS.(key); fi;
  N := OrderAvailable(p, n);
  if N = fail then SMALLIDS.(key) := fail; return fail; fi;
  ids := [];
  for i in [1..N] do
    G := SmallGroup(p^n, i);
    if Exponent(G) = p and NilpotencyClassOfGroup(G) = 2 then Add(ids, i); fi;
  od;
  SMALLIDS.(key) := ids;
  return ids;
end;
# ------------------------------------------------------------------ complete invariants of a space of forms (used for identification)
# rank distribution of the nonzero forms in the span of S (an invariant of the GL(d,p)-orbit)
RankProfile := function(p, d, S)
  local F, m, ranks, c, f, A, i, j, k, v;
  F := GF(p); m := Length(S); ranks := [];
  for c in Tuples(Elements(F), m) do
    if not IsZero(c) then
      f := c * S;
      A := NullMat(d, d, F);
      for i in [1..d-1] do for j in [i+1..d] do
        A[i][j] := f[PairIndex(d, i, j)]; A[j][i] := -f[PairIndex(d, i, j)];
      od; od;
      Add(ranks, RankMat(A));
    fi;
  od;
  return Collected(ranks);
end;
# invariant key of a space of forms: [d, m, rank profile, dim M, dim L^L, dim Z, capable]
InvKey := function(p, d, S)
  local li;
  li := LieInvariants(LieFromForms(p, d, S));
  return [d, Length(S), RankProfile(p, d, S), li.M, li.wedge, li.Z, li.capable];
end;
# SmallGroup identifier [order, i] of a group G of exponent p and class 2.
#   Uses IdGroup when the library supports it for this order; otherwise it matches the invariant key
#   (|Z|, |Aut|, rank profile of the commutator forms, dim M, capability) against the exponent-p class-2 groups of that order
#   and returns the id only if exactly one library group has the same key.
FindSmallId := function(G, p)
  local n, ids, L, key, hits, i, H, LH, Gkey, extra;
  n := LogP(p, Size(G));
  if IdGroupsAvailable(Size(G)) then return IdGroup(G); fi;
  ids := SmallIdsExpP(p, n);
  if ids = fail then return fail; fi;
  L := LieFromGroup(G, p);
  key := [InvKey(p, L.d, FormsOfLie(L)), Size(Centre(G)), Size(AutomorphismGroup(G))];
  hits := [];
  for i in ids do
    H := SmallGroup(p^n, i);
    if Size(Centre(H)) = Size(Centre(G)) and Size(DerivedSubgroup(H)) = Size(DerivedSubgroup(G)) then
      LH := LieFromGroup(H, p);
      if [InvKey(p, LH.d, FormsOfLie(LH)), Size(Centre(H)), Size(AutomorphismGroup(H))] = key then Add(hits, i); fi;
    fi;
  od;
  if Length(hits) = 1 then return [p^n, hits[1]]; fi;
  return fail;
end;
IdString := function(id)
  if id = fail then return "not in this SmallGrp installation (or not unique)"; fi;
  return Concatenation("SmallGroup(", String(id[1]), ",", String(id[2]), ")");
end;

# ------------------------------------------------------------------ naming a group / Lie algebra through the named types of the paper
# A group (Lie algebra) is named when its radical-free reduction has the same invariant key as a named type.
NAMEDCACHE := rec();
NameOf := function(p, d, S)
  local key, red, nt, types, keys, k;
  key := Concatenation("p", String(p));
  if not IsBound(NAMEDCACHE.(key)) then
    types := NamedTypes(p);
    NAMEDCACHE.(key) := rec(types := types, keys := List(types, x -> InvKey(p, x.d, x.Sl)));
  fi;
  red := ReduceForms(p, d, S);
  k := InvKey(p, red.d, red.S);
  for nt in [1..Length(NAMEDCACHE.(key).types)] do
    if NAMEDCACHE.(key).keys[nt] = k then
      types := ShallowCopy(NAMEDCACHE.(key).types[nt]);
      types.k := red.k;
      return types;
    fi;
  od;
  return rec(key := "unnamed", k := red.k, gname := "", lname := "", dbname := "-", d := red.d, m := red.m, invkey := k);
end;
NameStrings := function(nm, p)
  local g, l, db;
  if nm.key = "unnamed" then
    return rec(g := Concatenation("unnamed: reduced d'=", String(nm.d), ", m=", String(nm.m), " (rank profile ", String(nm.invkey[3]), ") x C_p^", String(nm.k)),
               l := Concatenation("unnamed: reduced d'=", String(nm.d), ", m=", String(nm.m), " + F^", String(nm.k)), db := "-");
  fi;
  g := nm.gname; l := nm.lname; db := nm.dbname;
  if nm.k > 0 then
    g := Concatenation(g, " x C_p^", String(nm.k));
    l := Concatenation(l, " + F^", String(nm.k));
    if nm.key = "E1" and nm.k = 2 then db := "N5_2";
    elif nm.key = "E1" and nm.k = 3 then db := "N6_2";
    elif nm.key = "E2" and nm.k = 1 then db := "N6_4";
    elif nm.key = "G1" and nm.k = 1 then db := "N6_8";
    else db := "(abelian summand; outside LieAlgDB dimensions 5, 6)"; fi;
  fi;
  return rec(g := g, l := l, db := db);
end;

# ------------------------------------------------------------------ orbits of GL(d,p) on m-dimensional subspaces of Lambda^2
Lam2 := function(g, d)
  local pairs;
  pairs := Combinations([1..d], 2);
  return List(pairs, pr -> List(pairs, qr -> g[pr[1]][qr[1]] * g[pr[2]][qr[2]] - g[pr[1]][qr[2]] * g[pr[2]][qr[1]]));
end;
OrbitRepresentatives := function(p, d, m)
  local N, G2, V, subs, orbs;
  N := d * (d - 1) / 2;
  G2 := Group(List(GeneratorsOfGroup(GL(d, p)), g -> Lam2(g, d)));
  V := GF(p)^N;
  subs := List(Subspaces(V, m), x -> BasisVectors(CanonicalBasis(x)));
  orbs := Orbits(G2, subs, OnSubspacesByCanonicalBasis);
  return List(orbs, o -> o[1]);
end;
# m = 2: every 2-dimensional space of forms contains a form of rank 2 or 4; take it as f1 (e12 or e12+e34) and
# let the stabilizer of <f1> act on the 2-dimensional spaces containing f1.   (Representatives may repeat.)
OrbitRepsM2 := function(p, d)
  local N, G2, V, F, f1list, f1, st, ph, comp, basisC, lines, subs, orbs, res, v;
  N := d*(d-1)/2; F := GF(p); V := F^N;
  G2 := Group(List(GeneratorsOfGroup(GL(d, p)), g -> Lam2(g, d)));
  f1list := [VecOf(p, d, [[1,1,2]])];
  if d >= 4 then Add(f1list, VecOf(p, d, [[1,1,2],[1,3,4]])); fi;
  res := [];
  for f1 in f1list do
    st := Stabilizer(G2, BasisVectors(CanonicalBasis(Subspace(V, [f1]))), OnSubspacesByCanonicalBasis);
    ph := PositionNonZero(f1);
    comp := Filtered([1..N], i -> i <> ph);
    basisC := List(comp, i -> BasisVectors(Basis(V))[i]);
    lines := List(Subspaces(Subspace(V, basisC), 1), x -> BasisVectors(CanonicalBasis(x))[1]);
    subs := List(lines, c -> BasisVectors(CanonicalBasis(Subspace(V, [f1, c]))));
    orbs := Orbits(st, subs, OnSubspacesByCanonicalBasis);
    Append(res, List(orbs, o -> o[1]));
  od;
  return res;
end;

PRIMES := [3,5];
# Stage "liealgdb" (optional; needs the GAP package LieAlgDB of S. Cicalo and W. de Graaf).  Skipped if the package is not installed.
# Names of the nilpotent Lie algebras of dimension 5 and 6 are those of the classification of Cicalo-de Graaf-Schneider
# (Linear Algebra Appl. 436 (2012)), as implemented in LieAlgDB:  N5_2, N5_4, N5_8, N6_k, N6_22(a), N6_26, ...
#   (a) LieAlgebraIdentification applied to OUR Lie algebras (paper table, padded by abelian summands F^k) must return the expected name;
#   (b) the LieAlgDB algebra NilpotentLieAlgebra(GF(p), [dim, k, a]) must have the same dim M, dim L^L and capability as ours (HAP).
if LoadPackage("liealgdb") = fail then
  Row("liealgdb", [["status", "package LieAlgDB is not installed: stage skipped"], ["ok", "n/a"]]);
else
  ParamClass := function(a, p)
    if IsZero(a) then return "0"; fi;
    if Legendre(IntFFE(a), p) = 1 then return "1"; fi;
    return "t";
  end;
  PadForms := function(p, d, k, S)
    local F, res, v, w, i, j;
    F := GF(p); res := [];
    for v in S do
      w := List([1..(d+k)*(d+k-1)/2], x -> Zero(F));
      for i in [1..d-1] do for j in [i+1..d] do
        w[PairIndex(d+k, i, j)] := v[PairIndex(d, i, j)];
      od; od;
      Add(res, w);
    od;
    return res;
  end;
  for p in PRIMES do
    Row("liealgdb_count", [["p", p], ["nilpotent_dim5", NrNilpotentLieAlgebras(GF(p), 5)], ["nilpotent_dim6", NrNilpotentLieAlgebras(GF(p), 6)]]);
    for nt in NamedTypes(p) do
      if nt.key <> "G5" then
        for k in [0..3] do
          dim := nt.d + nt.m + k;
          if dim = 5 or dim = 6 then
            ntk := ShallowCopy(nt); ntk.k := k;
            ns := NameStrings(ntk, p);
            A := MakeLieAlg(LieFromForms(p, nt.d + k, PadForms(p, nt.d, k, nt.Sl)));
            id := LieAlgebraIdentification(A);
            parts := SplitString(ns.db, "(");
            base := parts[1];
            cls := "";
            if Length(parts) > 1 then cls := SplitString(parts[2], ")")[1]; fi;
            gotbase := SplitString(id.name, "(")[1];
            pc := "-";
            if cls <> "" and Length(id.parameters) >= 1 and IsFFE(id.parameters[1]) then pc := ParamClass(id.parameters[1], p); fi;
            okid := (gotbase = base) and (cls = "" or pc = cls);
            # (b) the LieAlgDB algebra itself
            num := Int(SplitString(base, "_")[2]);
            if cls = "" then pars := [dim, num];
            elif cls = "0" then pars := [dim, num, Zero(GF(p))];
            elif cls = "1" then pars := [dim, num, One(GF(p))];
            else pars := [dim, num, NonResidue(p) * One(GF(p))]; fi;
            B := NilpotentLieAlgebra(GF(p), pars);
            hA := HapLieAlg(A); hB := HapLieAlg(B);
            okinv := (hA.M = hB.M) and (hA.wedge = hB.wedge) and (hA.capable = hB.capable);
            Row("liealgdb", [["p", p], ["lie_algebra", ns.l], ["dim", dim], ["expected_LieAlgDB_name", ns.db],
                             ["LieAlgDB_identification", id.name], ["identification_matches", okid],
                             ["M_ours", hA.M], ["M_LieAlgDB", hB.M], ["wedge_ours", hA.wedge], ["wedge_LieAlgDB", hB.wedge],
                             ["capable_ours", hA.capable], ["capable_LieAlgDB", hB.capable], ["invariants_match", okinv],
                             ["ok", okid and okinv]]);
          fi;
        od;
      fi;
    od;
  od;
fi;

Print("STAGE_COMPLETE\n");
QUIT;
