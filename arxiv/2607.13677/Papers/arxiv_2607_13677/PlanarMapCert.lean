module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.LocalCodec
public import Papers.arxiv_2607_13677.PlanarDegeneracy

/-!
# Local Certification of Combinatorial Planar Maps and Face Simulation

This module formalizes the `O(log n)`-bit 1-round local certification of a combinatorial planar
map `M : SimpleGraph.PlanarMap G` together with arbitrary face-replicated payloads `Payload` and
per-dart auxiliary payloads `DartAux` (used in `LocalCertification.lean` for low-treedepth
colorings, spanning-tree treedepth decompositions, and cyclic prefix-merge chains around both
vertices and faces; `main.tex:1250-1390`):

1. **5-degeneracy edge ownership**: each vertex owns at most `5` incident edges, storing rotation
   links, canonical face identifiers, cyclic indices (`rotIdx`, `faceIdx`), face payloads, and
   per-dart auxiliary records for both orientations of each owned edge.
2. **Euler's formula via spanning-tree sum aggregation**: three `SpanSumCert` instances certify
   `|V|`, `|E|`, and `|F|` globally on connected `G`, and `|V| + |F| = |E| + 2` reconstructs a
   genuine `M : SimpleGraph.PlanarMap G` via `SimpleGraph.PlanarMap.ofDartEulerChar`.
3. **Canonical orbit orderings**: `permOrbitEquiv` builds explicit cyclic bijections along both
   `M.rot` and `M.facePerm`, ensuring complete alignment between `PlanarMapCert` and the cyclic
   child-merge chains of `LocalCertification.lean`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Finite Permutation Orbit Bijections -/

section PermOrbits

private lemma exists_perm_pos_fix {X : Type*} [Finite X] (σ : Equiv.Perm X) (x₀ : X) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) x₀ = x₀ := by
  have _ : Fintype X := Fintype.ofFinite X
  have hnot : ¬ Function.Injective (fun i : Fin (Fintype.card X + 1) ↦ (σ ^ i.1) x₀) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    have h1 : (σ ^ i.1) ((σ ^ (j.1 - i.1)) x₀) = (σ ^ i.1) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i.1 + (j.1 - i.1) = j.1 by omega, ← hij]
    exact (σ ^ i.1).injective h1
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    have h1 : (σ ^ j.1) ((σ ^ (i.1 - j.1)) x₀) = (σ ^ j.1) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j.1 + (i.1 - j.1) = i.1 by omega, hij]
    exact (σ ^ j.1).injective h1

/-- Period of `x₀` under a permutation `σ` on a finite type `X`: the smallest `p > 0` with
`(σ ^ p) x₀ = x₀`. -/
noncomputable def permOrbitPeriod {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X) : ℕ :=
  @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_perm_pos_fix σ x₀)

/-- Positivity and fixed-point property of `permOrbitPeriod`. -/
theorem permOrbitPeriod_spec {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X) :
    0 < permOrbitPeriod σ x₀ ∧ (σ ^ permOrbitPeriod σ x₀) x₀ = x₀ ∧
    ∀ k : ℕ, 0 < k → k < permOrbitPeriod σ x₀ → (σ ^ k) x₀ ≠ x₀ := by
  have hsp := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (exists_perm_pos_fix σ x₀)
  refine ⟨hsp.1, hsp.2, fun k hk hlt heq ↦ ?_⟩
  exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) (exists_perm_pos_fix σ x₀) k hlt
    ⟨hk, heq⟩

/-- Reducing an integer power `(σ ^ k) x₀` modulo `permOrbitPeriod σ x₀`. -/
theorem perm_zpow_mod_period {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X) (k : ℤ) :
    (σ ^ k) x₀ = (σ ^ (k % (permOrbitPeriod σ x₀ : ℤ)).toNat) x₀ := by
  set p := permOrbitPeriod σ x₀
  have hp_pos : 0 < p := (permOrbitPeriod_spec σ x₀).1
  have hp_fix : (σ ^ p) x₀ = x₀ := (permOrbitPeriod_spec σ x₀).2.1
  have hp_zfix : ∀ q : ℤ, (σ ^ (p * q)) x₀ = x₀ := by
    intro q
    refine Int.induction_on q (by simp) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hp_fix, ih]
    · have h1 : (σ ^ (p : ℤ)) ((σ ^ ((p : ℤ) * (-(n : ℤ) - 1))) x₀) = x₀ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add,
          show (p : ℤ) + (p : ℤ) * (-(n : ℤ) - 1) = (p : ℤ) * (-(n : ℤ)) by ring, ih]
      exact (σ ^ (p : ℤ)).injective (h1.trans (by rw [zpow_natCast, hp_fix]))
  have hdiv : (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) = k := Int.mul_ediv_add_emod k (p : ℤ)
  have hmod_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
  have hto : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
  calc (σ ^ k) x₀
      = (σ ^ ((p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ))) x₀ := by rw [hdiv]
    _ = (σ ^ (k % (p : ℤ))) ((σ ^ ((p : ℤ) * (k / (p : ℤ)))) x₀) := by
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply]
    _ = (σ ^ (k % (p : ℤ))) x₀ := by rw [hp_zfix]
    _ = (σ ^ (k % (p : ℤ)).toNat) x₀ := by rw [← zpow_natCast, hto]

/-- Explicit cyclic bijection `Fin (permOrbitPeriod σ x₀) ≃ {x : X // σ.SameCycle x₀ x}` sending
`i` to `(σ ^ i.1) x₀`. -/
noncomputable def permOrbitEquiv {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X) :
    Fin (permOrbitPeriod σ x₀) ≃ {x : X // σ.SameCycle x₀ x} := by
  classical
  refine Equiv.ofBijective
    (fun i : Fin (permOrbitPeriod σ x₀) ↦
      ⟨(σ ^ i.1) x₀, ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    have hval : (σ ^ i.1) x₀ = (σ ^ j.1) x₀ := congrArg Subtype.val hij
    by_contra hne
    have hnv : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hnv with hlt | hgt
    · have hfix : (σ ^ (j.1 - i.1)) x₀ = x₀ := (σ ^ i.1).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.1 + (j.1 - i.1) = j.1 by omega, ← hval]
      exact (permOrbitPeriod_spec σ x₀).2.2 (j.1 - i.1) (by omega) (by omega) hfix
    · have hfix : (σ ^ (i.1 - j.1)) x₀ = x₀ := (σ ^ j.1).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j.1 + (i.1 - j.1) = i.1 by omega, hval]
      exact (permOrbitPeriod_spec σ x₀).2.2 (i.1 - j.1) (by omega) (by omega) hfix
  · rintro ⟨x, k, rfl⟩
    set p := permOrbitPeriod σ x₀
    have hp_pos : 0 < p := (permOrbitPeriod_spec σ x₀).1
    have hmod_lt : (k % (p : ℤ)).toNat < p := by
      have h1 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨⟨(k % (p : ℤ)).toNat, hmod_lt⟩, Subtype.ext ?_⟩
    exact (perm_zpow_mod_period σ x₀ k).symm

/-- Value of `permOrbitEquiv` on `i`. -/
theorem permOrbitEquiv_apply {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X)
    (i : Fin (permOrbitPeriod σ x₀)) :
    (permOrbitEquiv σ x₀ i).1 = (σ ^ i.1) x₀ := by
  rfl

/-- Applying `σ` advances `permOrbitEquiv` by `+ 1 mod period`. -/
theorem permOrbitEquiv_step {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X)
    (x : {x : X // σ.SameCycle x₀ x}) :
    ((permOrbitEquiv σ x₀).symm ⟨σ x.1, x.2.trans ⟨1, by simp⟩⟩).1 =
      (((permOrbitEquiv σ x₀).symm x).1 + 1) % permOrbitPeriod σ x₀ := by
  let e := permOrbitEquiv σ x₀
  let p := permOrbitPeriod σ x₀
  have hp : 0 < p := (permOrbitPeriod_spec σ x₀).1
  let i := e.symm x
  have hx : x.1 = (σ ^ i.1) x₀ := by
    have h1 := congrArg Subtype.val (e.apply_symm_apply x)
    rw [permOrbitEquiv_apply] at h1
    exact h1.symm
  have hnext : σ x.1 = (σ ^ ((i.1 + 1) % p)) x₀ := by
    rw [hx, ← Equiv.Perm.mul_apply, show σ * σ ^ i.1 = σ ^ (i.1 + 1) by rw [pow_succ']]
    by_cases hlt : i.1 + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = p := by omega
      rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
      exact (permOrbitPeriod_spec σ x₀).2.1
  have hfin : e.symm ⟨σ x.1, x.2.trans ⟨1, by simp⟩⟩ = ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [permOrbitEquiv_apply]
    exact hnext
  exact congrArg Fin.val hfin

/-- `permOrbitEquiv` maps `0` to `x₀`. -/
theorem permOrbitEquiv_symm_zero_iff {X : Type*} [Fintype X] (σ : Equiv.Perm X) (x₀ : X)
    (x : {x : X // σ.SameCycle x₀ x}) :
    ((permOrbitEquiv σ x₀).symm x).1 = 0 ↔ x.1 = x₀ := by
  let e := permOrbitEquiv σ x₀
  have hp : 0 < permOrbitPeriod σ x₀ := (permOrbitPeriod_spec σ x₀).1
  constructor
  · intro h0
    have hfin : e.symm x = ⟨0, hp⟩ := Fin.ext h0
    have h1 := congrArg Subtype.val (e.apply_symm_apply x)
    rw [hfin, permOrbitEquiv_apply] at h1
    simpa using h1.symm
  · intro hx
    have hfin : e ⟨0, hp⟩ = x := Subtype.ext (by rw [permOrbitEquiv_apply]; simpa using hx.symm)
    have := congrArg (fun z ↦ (e.symm z).1) hfin
    simpa using this.symm

end PermOrbits

/-! ### 2. Planar Map Certificate Structures and Codecs -/

section PlanarMapCertDefs

/-- Per-dart record stored inside an `OwnedEdgeRec` for a directed dart `(u → w)`. -/
@[ext]
structure DartRec (Payload DartAux : Type) where
  /-- Cyclic position `0 .. deg(u) - 1` of dart `(u → w)` around `u` under `M.rot`. -/
  rotIdx : ℕ
  /-- Identifier of the next neighbor `w'` with `M.rot (u → w) = (u → w')`. -/
  rotNextId : ℕ
  /-- Canonical face identifier `(id d₀.fst, id d₀.snd)` of the unique root dart `d₀` on `∂f`. -/
  faceId : ℕ × ℕ
  /-- Cyclic position `0 .. faceLen - 1` of this dart along `∂f` under `M.facePerm`. -/
  faceIdx : ℕ
  /-- Length `|∂f| ≥ 1` of this face's `M.facePerm`-cycle. -/
  faceLen : ℕ
  /-- Replicated face-level payload (constant across all darts of the same face). -/
  faceData : Payload
  /-- Per-dart auxiliary payload (e.g., prefix child-merge tables along `rot` and `facePerm`). -/
  aux : DartAux
deriving DecidableEq

/-- Edge record stored at the owning endpoint `u` for an undirected edge `{u, w}`. -/
@[ext]
structure OwnedEdgeRec (Payload DartAux : Type) where
  /-- Identifier of the non-owner endpoint `w`. -/
  otherId : ℕ
  /-- Dart record for the outgoing dart `(u → w)` from owner `u`. -/
  fwd : DartRec Payload DartAux
  /-- Dart record for the incoming dart `(w → u)` into owner `u`. -/
  bwd : DartRec Payload DartAux
deriving DecidableEq

/-- Vertex-level certificate for a combinatorial planar map `M : PlanarMap G` with face payload
`Payload` and per-dart auxiliary payload `DartAux`. -/
@[ext]
structure PlanarMapCert (Payload DartAux : Type) where
  /-- Owned incident edges (`≤ 5` by `5`-degeneracy). -/
  owned : List (OwnedEdgeRec Payload DartAux)
  /-- Certified spanning-tree sum of `|V|` (weight `1` per vertex). -/
  sumV : SpanSumCert
  /-- Certified spanning-tree sum of `|E|` (weight `owned.length` per vertex). -/
  sumE : SpanSumCert
  /-- Certified spanning-tree sum of `|F|` (weight = `# owned darts with faceIdx = 0`). -/
  sumF : SpanSumCert
deriving DecidableEq

/-- Prefix-free codec for `DartRec Payload DartAux`. -/
def dartRecCodec {P A : Type} (cP : Codec P) (cA : Codec A) : Codec (DartRec P A) :=
  (pairCodec natCodec
    (pairCodec natCodec
      (pairCodec (pairCodec natCodec natCodec)
        (pairCodec natCodec
          (pairCodec natCodec (pairCodec cP cA)))))).mapEquiv
    { toFun := fun p ↦
        ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
      invFun := fun r ↦
        (r.rotIdx, (r.rotNextId, (r.faceId, (r.faceIdx, (r.faceLen, (r.faceData, r.aux))))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Prefix-free codec for `OwnedEdgeRec Payload DartAux`. -/
def ownedEdgeCodec {P A : Type} (cP : Codec P) (cA : Codec A) : Codec (OwnedEdgeRec P A) :=
  (pairCodec natCodec (pairCodec (dartRecCodec cP cA) (dartRecCodec cP cA))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun e ↦ (e.otherId, (e.fwd, e.bwd))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Prefix-free codec for `PlanarMapCert Payload DartAux`. -/
def planarMapCertCodec {P A : Type} (cP : Codec P) (cA : Codec A) : Codec (PlanarMapCert P A) :=
  (pairCodec (listCodec (ownedEdgeCodec cP cA))
    (pairCodec spanSumCodec (pairCodec spanSumCodec spanSumCodec))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun c ↦ (c.owned, (c.sumV, (c.sumE, c.sumF)))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bit-length bound for `dartRecCodec`. -/
theorem dartRecCodec_length_le {P A : Type} (cP : Codec P) (cA : Codec A)
    {r : DartRec P A} {B MP MA : ℕ}
    (h1 : r.rotIdx ≤ B) (h2 : r.rotNextId ≤ B)
    (h3 : r.faceId.1 ≤ B) (h4 : r.faceId.2 ≤ B)
    (h5 : r.faceIdx ≤ B) (h6 : r.faceLen ≤ B)
    (hP : (cP.enc r.faceData).length ≤ MP) (hA : (cA.enc r.aux).length ≤ MA) :
    ((dartRecCodec cP cA).enc r).length ≤ 12 * Nat.log 2 B + MP + MA + 18 := by
  have l1 := natCodec_length_le_of_le h1
  have l2 := natCodec_length_le_of_le h2
  have l3 := natCodec_length_le_of_le h3
  have l4 := natCodec_length_le_of_le h4
  have l5 := natCodec_length_le_of_le h5
  have l6 := natCodec_length_le_of_le h6
  simp only [dartRecCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- Bit-length bound for `planarMapCertCodec`: when `c.owned.length ≤ 5`, all `ℕ` fields are
`≤ B`, every `faceData` encodes in `≤ MP` bits, and every `aux` encodes in `≤ MA` bits, the whole
certificate encodes in `≤ 160 * Nat.log 2 B + 10 * MP + 10 * MA + 250` bits. -/
theorem planarMapCertCodec_length_le {P A : Type} (cP : Codec P) (cA : Codec A)
    {c : PlanarMapCert P A} {B MP MA : ℕ}
    (hlen : c.owned.length ≤ 5)
    (he : ∀ e ∈ c.owned,
      e.otherId ≤ B ∧
      e.fwd.rotIdx ≤ B ∧ e.fwd.rotNextId ≤ B ∧ e.fwd.faceId.1 ≤ B ∧ e.fwd.faceId.2 ≤ B ∧
      e.fwd.faceIdx ≤ B ∧ e.fwd.faceLen ≤ B ∧
      (cP.enc e.fwd.faceData).length ≤ MP ∧ (cA.enc e.fwd.aux).length ≤ MA ∧
      e.bwd.rotIdx ≤ B ∧ e.bwd.rotNextId ≤ B ∧ e.bwd.faceId.1 ≤ B ∧ e.bwd.faceId.2 ≤ B ∧
      e.bwd.faceIdx ≤ B ∧ e.bwd.faceLen ≤ B ∧
      (cP.enc e.bwd.faceData).length ≤ MP ∧ (cA.enc e.bwd.aux).length ≤ MA)
    (hV : c.sumV.rootId ≤ B ∧ c.sumV.dist ≤ B ∧ c.sumV.parentId ≤ B ∧
      c.sumV.subSum ≤ B ∧ c.sumV.totalSum ≤ B)
    (hE : c.sumE.rootId ≤ B ∧ c.sumE.dist ≤ B ∧ c.sumE.parentId ≤ B ∧
      c.sumE.subSum ≤ B ∧ c.sumE.totalSum ≤ B)
    (hF : c.sumF.rootId ≤ B ∧ c.sumF.dist ≤ B ∧ c.sumF.parentId ≤ B ∧
      c.sumF.subSum ≤ B ∧ c.sumF.totalSum ≤ B) :
    ((planarMapCertCodec cP cA).enc c).length ≤
      160 * Nat.log 2 B + 10 * MP + 10 * MA + 250 := by
  have hedge : ∀ e ∈ c.owned,
      ((ownedEdgeCodec cP cA).enc e).length ≤ 26 * Nat.log 2 B + 2 * MP + 2 * MA + 39 := by
    intro e hmem
    obtain ⟨h0, hf1, hf2, hf3, hf4, hf5, hf6, hfP, hfA,
      hb1, hb2, hb3, hb4, hb5, hb6, hbP, hbA⟩ := he e hmem
    have l0 := natCodec_length_le_of_le h0
    have lf := dartRecCodec_length_le cP cA hf1 hf2 hf3 hf4 hf5 hf6 hfP hfA
    have lb := dartRecCodec_length_le cP cA hb1 hb2 hb3 hb4 hb5 hb6 hbP hbA
    simp only [ownedEdgeCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
    omega
  have hlist := listCodec_length_le (ownedEdgeCodec cP cA) hedge
  have hlen_enc : (natCodec.enc c.owned.length).length ≤ 7 := by
    have h1 := natCodec_length_le_of_le hlen
    have hlog5 : Nat.log 2 5 = 2 := by decide
    omega
  have hmul : c.owned.length * (26 * Nat.log 2 B + 2 * MP + 2 * MA + 39) ≤
      5 * (26 * Nat.log 2 B + 2 * MP + 2 * MA + 39) :=
    Nat.mul_le_mul_right _ hlen
  have lV := spanSumCodec_length_le hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2
  have lE := spanSumCodec_length_le hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2
  have lF := spanSumCodec_length_le hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2
  simp only [planarMapCertCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- Extract the outgoing dart record `(u → w)` from the endpoint certificates `c` (at `u`) and
`wc` (at `w`). -/
def edgeOutDart {P A : Type} (myId wid : ℕ)
    (c wc : PlanarMapCert P A) : Option (DartRec P A) :=
  match c.owned.find? (fun e ↦ decide (e.otherId = wid)) with
  | some e => some e.fwd
  | none =>
    match wc.owned.find? (fun e ↦ decide (e.otherId = myId)) with
    | some e => some e.bwd
    | none => none

/-- Evaluation formula for `edgeOutDart`. -/
theorem edgeOutDart_eq {P A : Type} (myId wid : ℕ) (c wc : PlanarMapCert P A) :
    edgeOutDart myId wid c wc =
      match c.owned.find? (fun e ↦ decide (e.otherId = wid)) with
      | some e => some e.fwd
      | none =>
        match wc.owned.find? (fun e ↦ decide (e.otherId = myId)) with
        | some e => some e.bwd
        | none => none := by rfl

/-- Extract the incoming dart record `(w → u)` from the endpoint certificates `c` (at `u`) and
`wc` (at `w`). -/
def edgeInDart {P A : Type} (myId wid : ℕ)
    (c wc : PlanarMapCert P A) : Option (DartRec P A) :=
  match c.owned.find? (fun e ↦ decide (e.otherId = wid)) with
  | some e => some e.bwd
  | none =>
    match wc.owned.find? (fun e ↦ decide (e.otherId = myId)) with
    | some e => some e.fwd
    | none => none

/-- Evaluation formula for `edgeInDart`. -/
theorem edgeInDart_eq {P A : Type} (myId wid : ℕ) (c wc : PlanarMapCert P A) :
    edgeInDart myId wid c wc =
      match c.owned.find? (fun e ↦ decide (e.otherId = wid)) with
      | some e => some e.bwd
      | none =>
        match wc.owned.find? (fun e ↦ decide (e.otherId = myId)) with
        | some e => some e.fwd
        | none => none := by rfl

/-- Face-root weight contributed by a vertex's owned edges (`# owned darts with faceIdx = 0`). -/
def faceRootWeight {P A : Type} (c : PlanarMapCert P A) : ℕ :=
  (c.owned.map fun e ↦
    (if e.fwd.faceIdx = 0 then 1 else 0) + (if e.bwd.faceIdx = 0 then 1 else 0)).sum

/-- Evaluation formula for `faceRootWeight`. -/
theorem faceRootWeight_eq {P A : Type} (c : PlanarMapCert P A) :
    faceRootWeight c =
      (c.owned.map fun e ↦
        (if e.fwd.faceIdx = 0 then 1 else 0) + (if e.bwd.faceIdx = 0 then 1 else 0)).sum := by
  rfl

/-- 1-round local verification predicate for `PlanarMapCert P A` at vertex `myId` with certificate
`c` and neighbor pairs `nbrs`. -/
def checkPlanarMapCert {P A : Type} [DecidableEq P] [DecidableEq A]
    (myId : ℕ) (c : PlanarMapCert P A) (nbrs : Finset (ℕ × PlanarMapCert P A)) : Bool :=
  let degOk := decide (0 < nbrs.card)
  let ownOk :=
    decide (c.owned.length ≤ 5 ∧ (c.owned.map OwnedEdgeRec.otherId).Nodup ∧
      (∀ e ∈ c.owned, ∃ p ∈ nbrs, p.1 = e.otherId) ∧
      (∀ p ∈ nbrs,
        (c.owned.filter fun e ↦ decide (e.otherId = p.1)).length +
        (p.2.owned.filter fun e ↦ decide (e.otherId = myId)).length = 1))
  let rotOk :=
    decide (
      (∀ p ∈ nbrs,
        (match edgeOutDart myId p.1 c p.2 with
        | some r =>
          decide (r.rotIdx < nbrs.card ∧
            ∃ q ∈ nbrs, q.1 = r.rotNextId ∧
              (match edgeOutDart myId q.1 c q.2 with
              | some rq => decide (rq.rotIdx = (r.rotIdx + 1) % nbrs.card)
              | none => false) = true)
        | none => false) = true) ∧
      (∀ p₁ ∈ nbrs, ∀ p₂ ∈ nbrs,
        (match edgeOutDart myId p₁.1 c p₁.2, edgeOutDart myId p₂.1 c p₂.2 with
        | some r₁, some r₂ => decide (r₁.rotIdx = r₂.rotIdx → p₁ = p₂)
        | _, _ => false) = true))
  let faceOk :=
    decide (∀ p ∈ nbrs,
      (match edgeInDart myId p.1 c p.2, edgeOutDart myId p.1 c p.2 with
      | some rIn, some rSym =>
        decide (0 < rIn.faceLen ∧ rIn.faceIdx < rIn.faceLen ∧
          (rIn.faceIdx = 0 ↔ rIn.faceId = (p.1, myId)) ∧
          ∃ q ∈ nbrs, q.1 = rSym.rotNextId ∧
            (match edgeOutDart myId q.1 c q.2 with
            | some rNext =>
              decide (rNext.faceId = rIn.faceId ∧ rNext.faceData = rIn.faceData ∧
                rNext.faceLen = rIn.faceLen ∧
                rNext.faceIdx = (rIn.faceIdx + 1) % rIn.faceLen)
            | none => false) = true)
      | _, _ => false) = true)
  let sumsOk :=
    checkSpanSum myId 1 c.sumV (nbrs.image fun p ↦ (p.1, p.2.sumV)) &&
    checkSpanSum myId c.owned.length c.sumE (nbrs.image fun p ↦ (p.1, p.2.sumE)) &&
    checkSpanSum myId (faceRootWeight c) c.sumF (nbrs.image fun p ↦ (p.1, p.2.sumF)) &&
    decide (c.sumV.totalSum + c.sumF.totalSum = c.sumE.totalSum + 2)
  degOk && ownOk && rotOk && faceOk && sumsOk

/-- Semantic characterization of `checkPlanarMapCert = true`. -/
theorem checkPlanarMapCert_iff {P A : Type} [DecidableEq P] [DecidableEq A]
    (myId : ℕ) (c : PlanarMapCert P A) (nbrs : Finset (ℕ × PlanarMapCert P A)) :
    checkPlanarMapCert myId c nbrs = true ↔
      0 < nbrs.card ∧
      c.owned.length ≤ 5 ∧ (c.owned.map OwnedEdgeRec.otherId).Nodup ∧
      (∀ e ∈ c.owned, ∃ p ∈ nbrs, p.1 = e.otherId) ∧
      (∀ p ∈ nbrs,
        (c.owned.filter fun e ↦ decide (e.otherId = p.1)).length +
        (p.2.owned.filter fun e ↦ decide (e.otherId = myId)).length = 1) ∧
      (∀ p ∈ nbrs, ∃ r, edgeOutDart myId p.1 c p.2 = some r ∧
        r.rotIdx < nbrs.card ∧
        ∃ q ∈ nbrs, q.1 = r.rotNextId ∧
          ∃ rq, edgeOutDart myId q.1 c q.2 = some rq ∧
            rq.rotIdx = (r.rotIdx + 1) % nbrs.card) ∧
      (∀ p₁ ∈ nbrs, ∀ p₂ ∈ nbrs,
        ∃ r₁ r₂, edgeOutDart myId p₁.1 c p₁.2 = some r₁ ∧
          edgeOutDart myId p₂.1 c p₂.2 = some r₂ ∧ (r₁.rotIdx = r₂.rotIdx → p₁ = p₂)) ∧
      (∀ p ∈ nbrs,
        ∃ rIn rSym, edgeInDart myId p.1 c p.2 = some rIn ∧
          edgeOutDart myId p.1 c p.2 = some rSym ∧
          0 < rIn.faceLen ∧ rIn.faceIdx < rIn.faceLen ∧
          (rIn.faceIdx = 0 ↔ rIn.faceId = (p.1, myId)) ∧
          ∃ q ∈ nbrs, q.1 = rSym.rotNextId ∧
            ∃ rNext, edgeOutDart myId q.1 c q.2 = some rNext ∧
              rNext.faceId = rIn.faceId ∧ rNext.faceData = rIn.faceData ∧
              rNext.faceLen = rIn.faceLen ∧ rNext.faceIdx = (rIn.faceIdx + 1) % rIn.faceLen) ∧
      checkSpanSum myId 1 c.sumV (nbrs.image fun p ↦ (p.1, p.2.sumV)) = true ∧
      checkSpanSum myId c.owned.length c.sumE (nbrs.image fun p ↦ (p.1, p.2.sumE)) = true ∧
      checkSpanSum myId (faceRootWeight c) c.sumF (nbrs.image fun p ↦ (p.1, p.2.sumF)) = true ∧
      c.sumV.totalSum + c.sumF.totalSum = c.sumE.totalSum + 2 := by
  unfold checkPlanarMapCert
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hdeg, hlen, hnd, hmem, hxor⟩, hrot1, hrot2⟩, hface⟩, ⟨⟨⟨hV, hE⟩, hF⟩, heul⟩⟩
    refine ⟨hdeg, hlen, hnd, hmem, hxor, ?_, ?_, ?_, hV, hE, hF, heul⟩
    · intro p hp
      have h := hrot1 p hp
      cases ho : edgeOutDart myId p.1 c p.2 with
      | none => simp [ho] at h
      | some r =>
        simp only [ho, decide_eq_true_eq] at h
        obtain ⟨hidx, q, hq, hqid, hqrot⟩ := h
        cases ho2 : edgeOutDart myId q.1 c q.2 with
        | none => simp [ho2] at hqrot
        | some rq =>
          simp only [ho2, decide_eq_true_eq] at hqrot
          exact ⟨r, rfl, hidx, q, hq, hqid, rq, ho2, hqrot⟩
    · intro p₁ hp₁ p₂ hp₂
      have h := hrot2 p₁ hp₁ p₂ hp₂
      cases ho1 : edgeOutDart myId p₁.1 c p₁.2 with
      | none => simp [ho1] at h
      | some r₁ =>
        cases ho2 : edgeOutDart myId p₂.1 c p₂.2 with
        | none => simp [ho1, ho2] at h
        | some r₂ =>
          simp only [ho1, ho2, decide_eq_true_eq] at h
          exact ⟨r₁, r₂, rfl, rfl, h⟩
    · intro p hp
      have h := hface p hp
      cases hin : edgeInDart myId p.1 c p.2 with
      | none => simp [hin] at h
      | some rIn =>
        cases ho : edgeOutDart myId p.1 c p.2 with
        | none => simp [hin, ho] at h
        | some rSym =>
          simp only [hin, ho, decide_eq_true_eq] at h
          obtain ⟨hpos, hlt, h0, q, hq, hqid, hnext⟩ := h
          cases ho2 : edgeOutDart myId q.1 c q.2 with
          | none => simp [ho2] at hnext
          | some rNext =>
            simp only [ho2, decide_eq_true_eq] at hnext
            exact ⟨rIn, rSym, rfl, rfl, hpos, hlt, h0, q, hq, hqid, rNext, ho2, hnext⟩
  · rintro ⟨hdeg, hlen, hnd, hmem, hxor, hrot1, hrot2, hface, hV, hE, hF, heul⟩
    refine ⟨⟨⟨⟨hdeg, hlen, hnd, hmem, hxor⟩, ?_, ?_⟩, ?_⟩, ⟨⟨⟨hV, hE⟩, hF⟩, heul⟩⟩
    · intro p hp
      obtain ⟨r, hr, hidx, q, hq, hqid, rq, hrq, hnext⟩ := hrot1 p hp
      rw [hr]
      exact decide_eq_true ⟨hidx, q, hq, hqid, by rw [hrq]; exact decide_eq_true hnext⟩
    · intro p₁ hp₁ p₂ hp₂
      obtain ⟨r₁, r₂, h1, h2, himp⟩ := hrot2 p₁ hp₁ p₂ hp₂
      rw [h1, h2]; exact decide_eq_true himp
    · intro p hp
      obtain ⟨rIn, rSym, hin, hsym, hpos, hlt, h0, q, hq, hqid, rNext, hrn, hnext⟩ := hface p hp
      rw [hin, hsym]
      exact decide_eq_true ⟨hpos, hlt, h0, q, hq, hqid, by rw [hrn]; exact decide_eq_true hnext⟩

/-- Lookup Characterization in a `Nodup`-`otherId` owned-edge list. -/
theorem find?_eq_some_iff_of_nodup_otherId {P A : Type} {L : List (OwnedEdgeRec P A)}
    (hnd : (L.map OwnedEdgeRec.otherId).Nodup) {tid : ℕ} {e : OwnedEdgeRec P A} :
    L.find? (fun x ↦ decide (x.otherId = tid)) = some e ↔ e ∈ L ∧ e.otherId = tid := by
  constructor
  · intro h
    have h2 := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true h2⟩
  · rintro ⟨hmem, hid⟩
    cases hf : L.find? (fun x ↦ decide (x.otherId = tid)) with
    | none =>
      have := List.find?_eq_none.mp hf e hmem
      simp [hid] at this
    | some e' =>
      have hmem' := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      have hid' : e'.otherId = tid := of_decide_eq_true h2
      have heq : e' = e := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        have hi' : i < (L.map OwnedEdgeRec.otherId).length := by simpa using hi
        have hj' : j < (L.map OwnedEdgeRec.otherId).length := by simpa using hj
        have hget : (L.map OwnedEdgeRec.otherId)[i]'hi' = (L.map OwnedEdgeRec.otherId)[j]'hj' := by
          simp only [List.getElem_map]; exact hid'.trans hid.symm
        have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hget
        subst hij; rfl
      rw [heq]

/-- Filter-length characterization in a `Nodup`-`otherId` owned-edge list. -/
theorem filter_length_eq_one_iff_nodup {P A : Type} {L : List (OwnedEdgeRec P A)}
    (hnd : (L.map OwnedEdgeRec.otherId).Nodup) (tid : ℕ) :
    (L.filter fun e ↦ decide (e.otherId = tid)).length ≤ 1 ∧
    ((L.filter fun e ↦ decide (e.otherId = tid)).length = 1 ↔ ∃ e ∈ L, e.otherId = tid) := by
  have hnd_filt : ((L.filter fun e ↦ decide (e.otherId = tid)).map OwnedEdgeRec.otherId).Nodup :=
    hnd.sublist (List.filter_sublist.map _)
  have hle : (L.filter fun e ↦ decide (e.otherId = tid)).length ≤ 1 := by
    cases hf : L.filter (fun e ↦ decide (e.otherId = tid)) with
    | nil => simp
    | cons e₁ tl =>
      cases tl with
      | nil => simp
      | cons e₂ tl' =>
        rw [hf] at hnd_filt
        have h1 : e₁.otherId = tid := by
          have := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).2; exact of_decide_eq_true this
        have h2 : e₂.otherId = tid := by
          have := (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
          exact of_decide_eq_true this
        rw [List.map_cons, List.map_cons, h1, h2] at hnd_filt
        exact ((List.nodup_cons.mp hnd_filt).1 List.mem_cons_self).elim
  refine ⟨hle, ?_⟩
  constructor
  · intro h1
    cases hf : L.filter (fun e ↦ decide (e.otherId = tid)) with
    | nil => rw [hf] at h1; simp at h1
    | cons e _ =>
      have hm := List.mem_filter.mp (hf ▸ List.mem_cons_self)
      exact ⟨e, hm.1, of_decide_eq_true hm.2⟩
  · rintro ⟨e, he, hid⟩
    have hpos : 0 < (L.filter fun e ↦ decide (e.otherId = tid)).length :=
      List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hid⟩⟩
    omega

end PlanarMapCertDefs

/-! ### 3. Soundness: Reconstructing a Genuine `PlanarMap G` -/

section PlanarMapCertSound

/-- **Soundness of `PlanarMapCert`**: on any finite connected nontrivial graph `G` with injective
identifiers `id`, if every vertex passes `checkPlanarMapCert`, then there exists a genuine
`M : SimpleGraph.PlanarMap G` whose darts, rotation indices, canonical face IDs, face indices,
and replicated face payloads agree with the certified records at every vertex and edge. -/
theorem planarMapCert_sound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {P A : Type} [DecidableEq P] [DecidableEq A]
    {id : V → ℕ} (hid : Function.Injective id) (cert : V → PlanarMapCert P A)
    (hacc : ∀ v : V,
      checkPlanarMapCert (id v) (cert v)
        ((G.neighborFinset v).image fun u ↦ (id u, cert u)) = true) :
    ∃ (M : PlanarMap G) (dRec : G.Dart → DartRec P A)
      (faceIdFn : Face M → ℕ × ℕ) (faceDataFn : Face M → P),
      (∀ d : G.Dart, edgeOutDart (id d.fst) (id d.snd) (cert d.fst) (cert d.snd) = some (dRec d)) ∧
      (∀ d : G.Dart, edgeInDart (id d.snd) (id d.fst) (cert d.snd) (cert d.fst) = some (dRec d)) ∧
      (∀ d : G.Dart, (dRec d).rotIdx < G.degree d.fst ∧
        id (M.rot d).snd = (dRec d).rotNextId ∧
        (dRec (M.rot d)).rotIdx = ((dRec d).rotIdx + 1) % G.degree d.fst) ∧
      (∀ v : V, ∀ d₁ d₂ : G.Dart, d₁.fst = v → d₂.fst = v →
        (dRec d₁).rotIdx = (dRec d₂).rotIdx → d₁ = d₂) ∧
      Function.Injective faceIdFn ∧
      (∀ d : G.Dart,
        (dRec d).faceId = faceIdFn (faceOf M d) ∧
        (dRec d).faceData = faceDataFn (faceOf M d) ∧
        0 < (dRec d).faceLen ∧ (dRec d).faceIdx < (dRec d).faceLen ∧
        (dRec (M.facePerm d)).faceIdx = ((dRec d).faceIdx + 1) % (dRec d).faceLen ∧
        (dRec (M.facePerm d)).faceLen = (dRec d).faceLen) ∧
      (∀ f : Face M, ∃! d : G.Dart, faceOf M d = f ∧ (dRec d).faceIdx = 0) ∧
      (∀ d : G.Dart, (dRec d).faceIdx = 0 ↔ (dRec d).faceId = (id d.fst, id d.snd)) ∧
      (∀ v : V, (cert v).sumV.totalSum = Fintype.card V) := by
  classical
  have hnbrs_card : ∀ v : V,
      ((G.neighborFinset v).image fun u ↦ (id u, cert u)).card = G.degree v := fun v ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ hid (congrArg Prod.fst h))]
    exact G.card_neighborFinset_eq_degree v
  -- Unpack local verification facts at every vertex `v`.
  have hunpack : ∀ v : V,
      0 < G.degree v ∧
      (cert v).owned.length ≤ 5 ∧
      ((cert v).owned.map OwnedEdgeRec.otherId).Nodup ∧
      (∀ e ∈ (cert v).owned, ∃ w : V, G.Adj v w ∧ id w = e.otherId) ∧
      (∀ w : V, G.Adj v w →
        ((cert v).owned.filter fun e ↦ decide (e.otherId = id w)).length +
        ((cert w).owned.filter fun e ↦ decide (e.otherId = id v)).length = 1) ∧
      (∀ w : V, G.Adj v w →
        ∃ r, edgeOutDart (id v) (id w) (cert v) (cert w) = some r ∧
          r.rotIdx < G.degree v ∧
          ∃ w' : V, G.Adj v w' ∧ id w' = r.rotNextId ∧
            ∃ rq, edgeOutDart (id v) (id w') (cert v) (cert w') = some rq ∧
              rq.rotIdx = (r.rotIdx + 1) % G.degree v) ∧
      (∀ w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ →
        ∃ r₁ r₂, edgeOutDart (id v) (id w₁) (cert v) (cert w₁) = some r₁ ∧
          edgeOutDart (id v) (id w₂) (cert v) (cert w₂) = some r₂ ∧
          (r₁.rotIdx = r₂.rotIdx → w₁ = w₂)) ∧
      (∀ w : V, G.Adj v w →
        ∃ rIn rSym, edgeInDart (id v) (id w) (cert v) (cert w) = some rIn ∧
          edgeOutDart (id v) (id w) (cert v) (cert w) = some rSym ∧
          0 < rIn.faceLen ∧ rIn.faceIdx < rIn.faceLen ∧
          (rIn.faceIdx = 0 ↔ rIn.faceId = (id w, id v)) ∧
          ∃ w' : V, G.Adj v w' ∧ id w' = rSym.rotNextId ∧
            ∃ rNext, edgeOutDart (id v) (id w') (cert v) (cert w') = some rNext ∧
              rNext.faceId = rIn.faceId ∧ rNext.faceData = rIn.faceData ∧
              rNext.faceLen = rIn.faceLen ∧ rNext.faceIdx = (rIn.faceIdx + 1) % rIn.faceLen) ∧
      (checkSpanSum (id v) 1 (cert v).sumV
          ((G.neighborFinset v).image fun u ↦ (id u, (cert u).sumV)) = true) ∧
      (checkSpanSum (id v) (cert v).owned.length (cert v).sumE
          ((G.neighborFinset v).image fun u ↦ (id u, (cert u).sumE)) = true) ∧
      (checkSpanSum (id v) (faceRootWeight (cert v)) (cert v).sumF
          ((G.neighborFinset v).image fun u ↦ (id u, (cert u).sumF)) = true) ∧
      ((cert v).sumV.totalSum + (cert v).sumF.totalSum = (cert v).sumE.totalSum + 2) := by
    intro v
    obtain ⟨hdeg, hlen, hnd, hmem, hxor, hrot1, hrot2, hface, hsV, hsE, hsF, heul⟩ :=
      (checkPlanarMapCert_iff (id v) (cert v) _).mp (hacc v)
    have himg : ∀ {β : Type} [DecidableEq β] (g : PlanarMapCert P A → β),
        ((G.neighborFinset v).image fun u ↦ (id u, cert u)).image (fun p ↦ (p.1, g p.2)) =
          (G.neighborFinset v).image fun u ↦ (id u, g (cert u)) := fun g ↦ by
      ext ⟨i, b⟩; simp
    refine ⟨by rwa [← hnbrs_card v], hlen, hnd, ?_, ?_, ?_, ?_, ?_,
      by rw [← himg]; exact hsV, by rw [← himg]; exact hsE, by rw [← himg]; exact hsF, heul⟩
    · intro e he
      obtain ⟨p, hp, hpe⟩ := hmem e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨w, (G.mem_neighborFinset v w).mp hw, hpe⟩
    · intro w hvw
      exact hxor (id w, cert w)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hvw))
    · intro w hvw
      obtain ⟨r, hr, hidx, q, hq, hqid, rq, hrq, hnext⟩ := hrot1 (id w, cert w)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hvw))
      rw [hnbrs_card v] at hidx hnext
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
      exact ⟨r, hr, hidx, w', (G.mem_neighborFinset v w').mp hw', hqid, rq, hrq, hnext⟩
    · intro w₁ w₂ h1 h2
      obtain ⟨r₁, r₂, ho1, ho2, himp⟩ := hrot2
        (id w₁, cert w₁) (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w₁).mpr h1))
        (id w₂, cert w₂) (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w₂).mpr h2))
      exact ⟨r₁, r₂, ho1, ho2, fun h ↦ hid (congrArg Prod.fst (himp h))⟩
    · intro w hvw
      obtain ⟨rIn, rSym, hin, hsym, hpos, hlt, h0, q, hq, hqid, rNext, hrn, hnext⟩ :=
        hface (id w, cert w) (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hvw))
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
      exact ⟨rIn, rSym, hin, hsym, hpos, hlt, h0, w', (G.mem_neighborFinset v w').mp hw', hqid,
        rNext, hrn, hnext⟩
  -- Ownership uniqueness and exact symmetry between `edgeOutDart` and `edgeInDart`.
  have hown_xor : ∀ {u w : V}, G.Adj u w →
      ((∃ e ∈ (cert u).owned, e.otherId = id w) ∧ ¬ ∃ e ∈ (cert w).owned, e.otherId = id u) ∨
      (¬ (∃ e ∈ (cert u).owned, e.otherId = id w) ∧ ∃ e ∈ (cert w).owned, e.otherId = id u) := by
    intro u w huw
    have hsum := (hunpack u).2.2.2.2.1 w huw
    have hu := filter_length_eq_one_iff_nodup (hunpack u).2.2.1 (id w)
    have hw := filter_length_eq_one_iff_nodup (hunpack w).2.2.1 (id u)
    by_cases h1 : ((cert u).owned.filter fun e ↦ decide (e.otherId = id w)).length = 1
    · have h2 : ((cert w).owned.filter fun e ↦ decide (e.otherId = id u)).length ≠ 1 := by omega
      exact Or.inl ⟨hu.2.mp h1, fun h ↦ h2 (hw.2.mpr h)⟩
    · have h2 : ((cert w).owned.filter fun e ↦ decide (e.otherId = id u)).length = 1 := by omega
      exact Or.inr ⟨fun h ↦ h1 (hu.2.mpr h), hw.2.mp h2⟩
  have hout_in_symm : ∀ {u w : V}, G.Adj u w →
      ∃ r : DartRec P A,
        edgeOutDart (id u) (id w) (cert u) (cert w) = some r ∧
        edgeInDart (id w) (id u) (cert w) (cert u) = some r := by
    intro u w huw
    rcases hown_xor huw with ⟨⟨e, he, hid_e⟩, hno⟩ | ⟨hno, ⟨e, he, hid_e⟩⟩
    · have hf1 : (cert u).owned.find? (fun x ↦ decide (x.otherId = id w)) = some e :=
        (find?_eq_some_iff_of_nodup_otherId (hunpack u).2.2.1).mpr ⟨he, hid_e⟩
      have hf2 : (cert w).owned.find? (fun x ↦ decide (x.otherId = id u)) = none := by
        cases h : (cert w).owned.find? (fun x ↦ decide (x.otherId = id u)) with
        | none => rfl
        | some e' =>
          have := (find?_eq_some_iff_of_nodup_otherId (hunpack w).2.2.1).mp h
          exact (hno ⟨e', this⟩).elim
      exact ⟨e.fwd, by simp [edgeOutDart, hf1], by simp [edgeInDart, hf2, hf1]⟩
    · have hf1 : (cert u).owned.find? (fun x ↦ decide (x.otherId = id w)) = none := by
        cases h : (cert u).owned.find? (fun x ↦ decide (x.otherId = id w)) with
        | none => rfl
        | some e' =>
          have := (find?_eq_some_iff_of_nodup_otherId (hunpack u).2.2.1).mp h
          exact (hno ⟨e', this⟩).elim
      have hf2 : (cert w).owned.find? (fun x ↦ decide (x.otherId = id u)) = some e :=
        (find?_eq_some_iff_of_nodup_otherId (hunpack w).2.2.1).mpr ⟨he, hid_e⟩
      exact ⟨e.bwd, by simp [edgeOutDart, hf1, hf2], by simp [edgeInDart, hf2]⟩
  let dRec : G.Dart → DartRec P A := fun d ↦ (hout_in_symm d.adj).choose
  have hrec_out : ∀ d : G.Dart,
      edgeOutDart (id d.fst) (id d.snd) (cert d.fst) (cert d.snd) = some (dRec d) :=
    fun d ↦ (hout_in_symm d.adj).choose_spec.1
  have hrec_in : ∀ d : G.Dart,
      edgeInDart (id d.snd) (id d.fst) (cert d.snd) (cert d.fst) = some (dRec d) :=
    fun d ↦ (hout_in_symm d.adj).choose_spec.2
  -- Build the vertex-rotation permutation `rot : Equiv.Perm G.Dart`.
  have hrot_step : ∀ d : G.Dart,
      (dRec d).rotIdx < G.degree d.fst ∧
      ∃ d' : G.Dart, d'.fst = d.fst ∧ id d'.snd = (dRec d).rotNextId ∧
        (dRec d').rotIdx = ((dRec d).rotIdx + 1) % G.degree d.fst := by
    intro d
    obtain ⟨r, hr, hidx, w', hw', hid', rq, hrq, hnext⟩ := (hunpack d.fst).2.2.2.2.2.1 d.snd d.adj
    have hreq : r = dRec d := Option.some.inj (hr.symm.trans (hrec_out d))
    subst hreq
    let d' : G.Dart := ⟨(d.fst, w'), hw'⟩
    have hrq_eq : rq = dRec d' := Option.some.inj (hrq.symm.trans (hrec_out d'))
    subst hrq_eq
    exact ⟨hidx, d', rfl, hid', hnext⟩
  have hrot_inj : ∀ {d₁ d₂ : G.Dart},
      d₁.fst = d₂.fst → (dRec d₁).rotIdx = (dRec d₂).rotIdx → d₁ = d₂ := by
    intro d₁ d₂ hfst hidx
    obtain ⟨r₁, r₂, ho1, ho2, himp⟩ :=
      (hunpack d₁.fst).2.2.2.2.2.2.1 d₁.snd d₂.snd d₁.adj (hfst ▸ d₂.adj)
    have h1 : r₁ = dRec d₁ := Option.some.inj (ho1.symm.trans (hrec_out d₁))
    have h2 : r₂ = dRec d₂ := by
      have ho2' : edgeOutDart (id d₁.fst) (id d₂.snd) (cert d₁.fst) (cert d₂.snd) =
          some (dRec d₂) := by have := hrec_out d₂; rwa [← hfst] at this
      exact Option.some.inj (ho2.symm.trans ho2')
    subst h1; subst h2
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst (himp hidx))
  let rotFun : G.Dart → G.Dart := fun d ↦ (hrot_step d).2.choose
  have hrotFun_spec : ∀ d : G.Dart,
      (rotFun d).fst = d.fst ∧ id (rotFun d).snd = (dRec d).rotNextId ∧
      (dRec (rotFun d)).rotIdx = ((dRec d).rotIdx + 1) % G.degree d.fst :=
    fun d ↦ (hrot_step d).2.choose_spec
  have hrotFun_inj : Function.Injective rotFun := by
    intro d₁ d₂ h
    have hfst : d₁.fst = d₂.fst := by
      have h1 := (hrotFun_spec d₁).1
      have h2 := (hrotFun_spec d₂).1
      rw [h] at h1; exact h1.symm.trans h2
    have hmod : ((dRec d₁).rotIdx + 1) % G.degree d₁.fst =
        ((dRec d₂).rotIdx + 1) % G.degree d₁.fst := by
      have h1 := (hrotFun_spec d₁).2.2
      have h2 := (hrotFun_spec d₂).2.2
      rw [h] at h1
      rw [← h1, h2, hfst]
    have hl1 := (hrot_step d₁).1
    have hl2 : (dRec d₂).rotIdx < G.degree d₁.fst := hfst ▸ (hrot_step d₂).1
    have hidx : (dRec d₁).rotIdx = (dRec d₂).rotIdx := by
      by_cases h1 : (dRec d₁).rotIdx + 1 < G.degree d₁.fst <;>
      by_cases h2 : (dRec d₂).rotIdx + 1 < G.degree d₁.fst
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · have he2 : (dRec d₂).rotIdx + 1 = G.degree d₁.fst := by omega
        rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at hmod; omega
      · have he1 : (dRec d₁).rotIdx + 1 = G.degree d₁.fst := by omega
        rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
      · omega
    exact hrot_inj hfst hidx
  have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let rot : Equiv.Perm G.Dart :=
    Equiv.ofBijective rotFun (Finite.injective_iff_bijective.mp hrotFun_inj)
  have hrot_apply : ∀ d : G.Dart, rot d = rotFun d := fun _ ↦ rfl
  have hrot_pow_fst : ∀ (k : ℕ) (d : G.Dart), ((rot ^ k) d).fst = d.fst := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d; rw [pow_succ', Equiv.Perm.mul_apply, hrot_apply, (hrotFun_spec _).1, ih]
  have hrot_pow_idx : ∀ (k : ℕ) (d : G.Dart),
      (dRec ((rot ^ k) d)).rotIdx = ((dRec d).rotIdx + k) % G.degree d.fst := by
    intro k
    induction k with
    | zero =>
      intro d; simp [Nat.mod_eq_of_lt (hrot_step d).1]
    | succ k ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, hrot_apply, (hrotFun_spec _).2.2,
        hrot_pow_fst k d, ih d, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hrot_sameCycle : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    set deg := G.degree d₁.fst
    have hdeg : 0 < deg := (hunpack d₁.fst).1
    have h1 := (hrot_step d₁).1
    have h2 : (dRec d₂).rotIdx < deg := by
      have hdeg_eq : deg = G.degree d₂.fst := congrArg (fun v ↦ G.degree v) hfst
      rw [hdeg_eq]; exact (hrot_step d₂).1
    let step : ℕ := (deg + (dRec d₂).rotIdx - (dRec d₁).rotIdx) % deg
    refine ⟨(step : ℤ), ?_⟩
    rw [zpow_natCast]
    apply hrot_inj ((hrot_pow_fst step d₁).trans hfst)
    rw [hrot_pow_idx step d₁]
    have hadd : ((dRec d₁).rotIdx + step) % deg = (dRec d₂).rotIdx := by
      dsimp only [step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show (dRec d₁).rotIdx + (deg + (dRec d₂).rotIdx - (dRec d₁).rotIdx) =
          deg + (dRec d₂).rotIdx by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    exact hadd
  -- Verify face-boundary recurrence for `fPerm := rot * G.dartSymmPerm`.
  let fPerm : Equiv.Perm G.Dart := rot * G.dartSymmPerm
  have hface_step : ∀ d : G.Dart,
      0 < (dRec d).faceLen ∧ (dRec d).faceIdx < (dRec d).faceLen ∧
      ((dRec d).faceIdx = 0 ↔ (dRec d).faceId = (id d.fst, id d.snd)) ∧
      (dRec (fPerm d)).faceId = (dRec d).faceId ∧
      (dRec (fPerm d)).faceData = (dRec d).faceData ∧
      (dRec (fPerm d)).faceLen = (dRec d).faceLen ∧
      (dRec (fPerm d)).faceIdx = ((dRec d).faceIdx + 1) % (dRec d).faceLen := by
    intro d
    obtain ⟨rIn, rSym, hin, hsym, hpos, hlt, h0, w', hw', hqid, rNext, hrn, hnext⟩ :=
      (hunpack d.snd).2.2.2.2.2.2.2.1 d.fst d.adj.symm
    have hIn : rIn = dRec d := Option.some.inj (hin.symm.trans (hrec_in d))
    have hSym : rSym = dRec d.symm := Option.some.inj (hsym.symm.trans (hrec_out d.symm))
    subst hIn; subst hSym
    have hd'_eq : fPerm d = ⟨(d.snd, w'), hw'⟩ := by
      have h1 := hrotFun_spec d.symm
      have hfst : (fPerm d).fst = d.snd := h1.1
      have hsnd : (fPerm d).snd = w' := hid (h1.2.1.trans hqid.symm)
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
    have hN : rNext = dRec (fPerm d) := by
      have ho' : edgeOutDart (id d.snd) (id w') (cert d.snd) (cert w') =
          some (dRec (fPerm d)) := by
        have := hrec_out (fPerm d); rw [hd'_eq] at this ⊢; exact this
      exact Option.some.inj (hrn.symm.trans ho')
    subst hN
    exact ⟨hpos, hlt, h0, hnext.1, hnext.2.1, hnext.2.2.1, hnext.2.2.2⟩
  -- Along `fPerm^k`, `faceId`/`faceData`/`faceLen` stay constant; `faceIdx` advances mod `faceLen`.
  have hfPerm_pow : ∀ (k : ℕ) (d : G.Dart),
      (dRec ((fPerm ^ k) d)).faceId = (dRec d).faceId ∧
      (dRec ((fPerm ^ k) d)).faceData = (dRec d).faceData ∧
      (dRec ((fPerm ^ k) d)).faceLen = (dRec d).faceLen ∧
      (dRec ((fPerm ^ k) d)).faceIdx = ((dRec d).faceIdx + k) % (dRec d).faceLen := by
    intro k
    induction k with
    | zero =>
      intro d
      exact ⟨rfl, rfl, rfl, (Nat.mod_eq_of_lt (hface_step d).2.1).symm⟩
    | succ k ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hst := hface_step ((fPerm ^ k) d)
      have hih := ih d
      refine ⟨hst.2.2.2.1.trans hih.1, hst.2.2.2.2.1.trans hih.2.1,
        hst.2.2.2.2.2.1.trans hih.2.2.1, ?_⟩
      rw [hst.2.2.2.2.2.2, hih.2.2.1, hih.2.2.2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        add_assoc]
  have hfPerm_sameCycle_inv : ∀ {d₁ d₂ : G.Dart}, fPerm.SameCycle d₁ d₂ →
      (dRec d₁).faceId = (dRec d₂).faceId ∧ (dRec d₁).faceData = (dRec d₂).faceData ∧
      (dRec d₁).faceLen = (dRec d₂).faceLen := by
    rintro d₁ d₂ ⟨k, rfl⟩
    rw [perm_zpow_mod_period fPerm d₁ k]
    have h := hfPerm_pow (k % (permOrbitPeriod fPerm d₁ : ℤ)).toNat d₁
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
  -- Every `fPerm`-orbit has a unique dart with `faceIdx = 0`.
  have horbit_unique_root : ∀ d : G.Dart,
      ∃! d₀ : G.Dart, fPerm.SameCycle d d₀ ∧ (dRec d₀).faceIdx = 0 := by
    intro d
    have hpos := (hface_step d).1
    have hlt := (hface_step d).2.1
    let step := (dRec d).faceLen - (dRec d).faceIdx
    let d₀ := (fPerm ^ step) d
    have hd₀_sc : fPerm.SameCycle d d₀ := ⟨(step : ℤ), by rw [zpow_natCast]⟩
    have hd₀_idx : (dRec d₀).faceIdx = 0 := by
      have h := (hfPerm_pow step d).2.2.2
      dsimp only [d₀, step] at h ⊢
      rw [h, show (dRec d).faceIdx + ((dRec d).faceLen - (dRec d).faceIdx) =
          (dRec d).faceLen by omega, Nat.mod_self]
    refine ⟨d₀, ⟨hd₀_sc, hd₀_idx⟩, ?_⟩
    rintro d₁ ⟨hsc, hidx1⟩
    have hsame_id : (dRec d₁).faceId = (dRec d₀).faceId :=
      (hfPerm_sameCycle_inv (hsc.symm.trans hd₀_sc)).1
    have h1 := ((hface_step d₁).2.2.1).mp hidx1
    have h0 := ((hface_step d₀).2.2.1).mp hd₀_idx
    have hpair : (id d₁.fst, id d₁.snd) = (id d₀.fst, id d₀.snd) :=
      h1.symm.trans (hsame_id.trans h0)
    exact SimpleGraph.Dart.ext _ _
      (Prod.ext (hid (congrArg Prod.fst hpair)) (hid (congrArg Prod.snd hpair)))
  -- Compute `orbitCount rot = |V|`, `orbitCount dartSymmPerm = totalE`, `|Dart| = 2 * totalE`,
  -- and `orbitCount fPerm = totalF` via exact bijections!
  have hsumV := spanSumCert_sound hconn hid (fun _ ↦ 1) (fun v ↦ (cert v).sumV)
    (fun v ↦ (hunpack v).2.2.2.2.2.2.2.2.1)
  have hsumE := spanSumCert_sound hconn hid (fun v ↦ (cert v).owned.length) (fun v ↦ (cert v).sumE)
    (fun v ↦ (hunpack v).2.2.2.2.2.2.2.2.2.1)
  have hsumF := spanSumCert_sound hconn hid (fun v ↦ faceRootWeight (cert v))
    (fun v ↦ (cert v).sumF) (fun v ↦ (hunpack v).2.2.2.2.2.2.2.2.2.2.1)
  -- Bijection between owned darts `(Σ v, Fin (cert v).owned.length × Bool)` and `G.Dart`.
  let ownedDartFun : (Σ v : V, Fin (cert v).owned.length × Bool) → G.Dart := fun x ↦
    let e := (cert x.1).owned[x.2.1.1]'x.2.1.2
    let h := (hunpack x.1).2.2.2.1 e (List.getElem_mem x.2.1.2)
    if x.2.2 then ⟨(x.1, h.choose), h.choose_spec.1⟩
    else ⟨(h.choose, x.1), h.choose_spec.1.symm⟩
  have howned_rec : ∀ x : (Σ v : V, Fin (cert v).owned.length × Bool),
      dRec (ownedDartFun x) =
        let e := (cert x.1).owned[x.2.1.1]'x.2.1.2
        if x.2.2 then e.fwd else e.bwd := by
    rintro ⟨v, i, b⟩
    set e := (cert v).owned[i.1]'i.2
    set h := (hunpack v).2.2.2.1 e (List.getElem_mem i.2)
    have hfind : (cert v).owned.find? (fun x ↦ decide (x.otherId = id h.choose)) = some e :=
      (find?_eq_some_iff_of_nodup_otherId (hunpack v).2.2.1).mpr
        ⟨List.getElem_mem i.2, h.choose_spec.2.symm⟩
    cases b with
    | true =>
      have ho := hrec_out (ownedDartFun ⟨v, i, true⟩)
      simp only [ownedDartFun, ↓reduceIte, edgeOutDart, hfind] at ho
      exact (Option.some.inj ho).symm
    | false =>
      have hi := hrec_in (ownedDartFun ⟨v, i, false⟩)
      simp only [ownedDartFun, Bool.false_eq_true, ↓reduceIte, edgeInDart, hfind] at hi
      exact (Option.some.inj hi).symm
  have howned_bij : Function.Bijective ownedDartFun := by
    constructor
    · rintro ⟨v₁, i₁, b₁⟩ ⟨v₂, i₂, b₂⟩ heq
      set e₁ := (cert v₁).owned[i₁.1]'i₁.2
      set e₂ := (cert v₂).owned[i₂.1]'i₂.2
      set h₁ := (hunpack v₁).2.2.2.1 e₁ (List.getElem_mem i₁.2)
      set h₂ := (hunpack v₂).2.2.2.1 e₂ (List.getElem_mem i₂.2)
      have hnd1 := (hunpack v₁).2.2.1
      cases b₁ <;> cases b₂
      · have hv : v₁ = v₂ := congrArg (fun d : G.Dart ↦ d.snd) heq
        subst hv
        have hw : h₁.choose = h₂.choose := congrArg (fun d : G.Dart ↦ d.fst) heq
        have heid : e₁.otherId = e₂.otherId :=
          h₁.choose_spec.2.symm.trans ((congrArg id hw).trans h₂.choose_spec.2)
        have h1' : i₁.1 < ((cert v₁).owned.map OwnedEdgeRec.otherId).length := by
          simp
        have h2' : i₂.1 < ((cert v₁).owned.map OwnedEdgeRec.otherId).length := by
          simp
        have hget : ((cert v₁).owned.map OwnedEdgeRec.otherId)[i₁.1]'h1' =
            ((cert v₁).owned.map OwnedEdgeRec.otherId)[i₂.1]'h2' := by
          simp only [List.getElem_map]; exact heid
        have hi : i₁ = i₂ := Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp hget)
        subst hi; rfl
      · have hv2 : h₁.choose = v₂ := congrArg (fun d : G.Dart ↦ d.fst) heq
        have hv1 : v₁ = h₂.choose := congrArg (fun d : G.Dart ↦ d.snd) heq
        have huw : G.Adj v₁ v₂ := hv2 ▸ h₁.choose_spec.1
        have hm1 : ∃ e ∈ (cert v₁).owned, e.otherId = id v₂ :=
          ⟨e₁, List.getElem_mem i₁.2, hv2 ▸ h₁.choose_spec.2.symm⟩
        have hm2 : ∃ e ∈ (cert v₂).owned, e.otherId = id v₁ :=
          ⟨e₂, List.getElem_mem i₂.2, hv1 ▸ h₂.choose_spec.2.symm⟩
        rcases hown_xor huw with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact (hno hm2).elim
        · exact (hno hm1).elim
      · have hv1 : v₁ = h₂.choose := congrArg (fun d : G.Dart ↦ d.fst) heq
        have hv2 : h₁.choose = v₂ := congrArg (fun d : G.Dart ↦ d.snd) heq
        have huw : G.Adj v₁ v₂ := hv2 ▸ h₁.choose_spec.1
        have hm1 : ∃ e ∈ (cert v₁).owned, e.otherId = id v₂ :=
          ⟨e₁, List.getElem_mem i₁.2, hv2 ▸ h₁.choose_spec.2.symm⟩
        have hm2 : ∃ e ∈ (cert v₂).owned, e.otherId = id v₁ :=
          ⟨e₂, List.getElem_mem i₂.2, hv1 ▸ h₂.choose_spec.2.symm⟩
        rcases hown_xor huw with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact (hno hm2).elim
        · exact (hno hm1).elim
      · have hv : v₁ = v₂ := congrArg (fun d : G.Dart ↦ d.fst) heq
        subst hv
        have hw : h₁.choose = h₂.choose := congrArg (fun d : G.Dart ↦ d.snd) heq
        have heid : e₁.otherId = e₂.otherId :=
          h₁.choose_spec.2.symm.trans ((congrArg id hw).trans h₂.choose_spec.2)
        have h1' : i₁.1 < ((cert v₁).owned.map OwnedEdgeRec.otherId).length := by
          simp
        have h2' : i₂.1 < ((cert v₁).owned.map OwnedEdgeRec.otherId).length := by
          simp
        have hget : ((cert v₁).owned.map OwnedEdgeRec.otherId)[i₁.1]'h1' =
            ((cert v₁).owned.map OwnedEdgeRec.otherId)[i₂.1]'h2' := by
          simp only [List.getElem_map]; exact heid
        have hi : i₁ = i₂ := Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp hget)
        subst hi; rfl
    · intro d
      rcases hown_xor d.adj with ⟨⟨e, he, hid_e⟩, _⟩ | ⟨_, ⟨e, he, hid_e⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        refine ⟨⟨d.fst, ⟨i, hi⟩, true⟩, ?_⟩
        set h := (hunpack d.fst).2.2.2.1 ((cert d.fst).owned[i]'hi) (List.getElem_mem hi)
        have hw : h.choose = d.snd := hid (h.choose_spec.2.trans hid_e)
        exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl hw)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        refine ⟨⟨d.snd, ⟨i, hi⟩, false⟩, ?_⟩
        set h := (hunpack d.snd).2.2.2.1 ((cert d.snd).owned[i]'hi) (List.getElem_mem hi)
        have hw : h.choose = d.fst := hid (h.choose_spec.2.trans hid_e)
        exact SimpleGraph.Dart.ext _ _ (Prod.ext hw rfl)
  let eDart : (Σ v : V, Fin (cert v).owned.length × Bool) ≃ G.Dart :=
    Equiv.ofBijective ownedDartFun howned_bij
  -- Count `|Dart|`, `orbitCount rot`, `orbitCount dartSymmPerm`, and `orbitCount fPerm`.
  have hcard_dart : Fintype.card G.Dart = 2 * ∑ v : V, (cert v).owned.length := by
    rw [← Fintype.card_congr eDart, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.mul_sum, mul_comm]
  have horb_rot : TauCeti.orbitCount rot = Fintype.card V := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hfst_zpow : ∀ (k : ℤ) (d : G.Dart), ((rot ^ k) d).fst = d.fst := fun k d ↦ by
      rw [perm_zpow_mod_period rot d k]; exact hrot_pow_fst _ d
    let φ : Quotient (Equiv.Perm.SameCycle.setoid rot) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hbij : Function.Bijective φ := by
      refine ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
      · induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        exact Quotient.sound (hrot_sameCycle d₁ d₂ h)
      · have hpos := (hunpack v).1
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree v])
        exact ⟨⟦⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩⟧, rfl⟩
    exact Fintype.card_congr (Equiv.ofBijective φ hbij)
  have horb_symm : TauCeti.orbitCount G.dartSymmPerm = ∑ v : V, (cert v).owned.length := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    let ψ : (Σ v : V, Fin (cert v).owned.length) →
        Quotient (Equiv.Perm.SameCycle.setoid G.dartSymmPerm) :=
      fun x ↦ ⟦ownedDartFun ⟨x.1, x.2, true⟩⟧
    have hbij : Function.Bijective ψ := by
      constructor
      · rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ heq
        have hsc : G.dartSymmPerm.SameCycle (ownedDartFun ⟨v₁, i₁, true⟩)
            (ownedDartFun ⟨v₂, i₂, true⟩) := Quotient.exact heq
        obtain ⟨k, hk⟩ := hsc
        have hcase : ownedDartFun ⟨v₂, i₂, true⟩ = ownedDartFun ⟨v₁, i₁, true⟩ ∨
            ownedDartFun ⟨v₂, i₂, true⟩ = (ownedDartFun ⟨v₁, i₁, true⟩).symm := by
          have hinv : G.dartSymmPerm * G.dartSymmPerm = 1 :=
            Equiv.Perm.ext fun d ↦ G.involutive_dartSymmPerm d
          have hz : ∀ m : ℤ, (G.dartSymmPerm ^ m) = 1 ∨ (G.dartSymmPerm ^ m) = G.dartSymmPerm := by
            intro m
            refine Int.induction_on m (Or.inl (zpow_zero _)) (fun _ ih ↦ ?_) (fun _ ih ↦ ?_)
            · rcases ih with h | h
              · exact Or.inr (by rw [zpow_add_one, h, one_mul])
              · exact Or.inl (by rw [zpow_add_one, h, hinv])
            · have hinv1 : G.dartSymmPerm⁻¹ = G.dartSymmPerm :=
                inv_eq_iff_mul_eq_one.mpr hinv
              rcases ih with h | h
              · exact Or.inr (by rw [zpow_sub_one, h, one_mul, hinv1])
              · exact Or.inl (by rw [zpow_sub_one, h, hinv1, hinv])
          rcases hz k with h1 | h1
          · rw [h1, Equiv.Perm.coe_one, id_eq] at hk; exact Or.inl hk.symm
          · rw [h1] at hk; exact Or.inr hk.symm
        rcases hcase with h1 | h2
        · have hpair := howned_bij.1 h1.symm
          cases hpair; rfl
        · have hsym_eq : (ownedDartFun ⟨v₁, i₁, true⟩).symm = ownedDartFun ⟨v₁, i₁, false⟩ := rfl
          rw [hsym_eq] at h2
          have hpair := howned_bij.1 h2
          obtain ⟨hv, hheq⟩ := Sigma.mk.inj_iff.mp hpair
          subst hv
          have hpeq := eq_of_heq hheq
          simp at hpeq
      · intro q
        induction q using Quotient.inductionOn with | _ d =>
        obtain ⟨⟨v, i, b⟩, hdb⟩ := howned_bij.2 d
        refine ⟨⟨v, i⟩, ?_⟩
        dsimp only [ψ]
        cases b with
        | true => rw [hdb]
        | false =>
          apply Quotient.sound
          refine ⟨1, ?_⟩
          rw [zpow_one, SimpleGraph.dartSymmPerm_apply, ← hdb]
          rfl
    have hcard := Fintype.card_congr (Equiv.ofBijective ψ hbij)
    rw [← hcard, Fintype.card_sigma]
    simp
  have horb_face : TauCeti.orbitCount fPerm = ∑ v : V, faceRootWeight (cert v) := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    let Roots := {d : G.Dart // (dRec d).faceIdx = 0}
    let θ : Roots → Quotient (Equiv.Perm.SameCycle.setoid fPerm) := fun r ↦ ⟦r.1⟧
    have hθ_bij : Function.Bijective θ := by
      constructor
      · rintro ⟨d₁, h1⟩ ⟨d₂, h2⟩ heq
        have hsc : fPerm.SameCycle d₁ d₂ := Quotient.exact heq
        obtain ⟨d₀, _, huniq⟩ := horbit_unique_root d₁
        have e1 := huniq d₁ ⟨Equiv.Perm.SameCycle.refl _ _, h1⟩
        have e2 := huniq d₂ ⟨hsc, h2⟩
        exact Subtype.ext (e1.trans e2.symm)
      · intro q
        induction q using Quotient.inductionOn with | _ d =>
        obtain ⟨d₀, ⟨hsc, h0⟩, _⟩ := horbit_unique_root d
        exact ⟨⟨d₀, h0⟩, Quotient.sound hsc.symm⟩
    rw [← Fintype.card_congr (Equiv.ofBijective θ hθ_bij)]
    let RootsOwned := {x : (Σ v : V, Fin (cert v).owned.length × Bool) //
      (dRec (eDart x)).faceIdx = 0}
    have hcard_r : Fintype.card Roots = Fintype.card RootsOwned := by
      refine Fintype.card_congr
        { toFun := fun r ↦ ⟨eDart.symm r.1, by simpa using r.2⟩
          invFun := fun x ↦ ⟨eDart x.1, x.2⟩
          left_inv := fun r ↦ Subtype.ext (eDart.apply_symm_apply r.1)
          right_inv := fun x ↦ Subtype.ext (eDart.symm_apply_apply x.1) }
    rw [hcard_r]
    have hsum_r : Fintype.card RootsOwned =
        ∑ x : (Σ v : V, Fin (cert v).owned.length × Bool),
          if (dRec (eDart x)).faceIdx = 0 then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [hsum_r, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [show ∀ p : Fin (cert v).owned.length × Bool,
        (if (dRec (eDart ⟨v, p⟩)).faceIdx = 0 then 1 else 0) =
          if (if p.2 then ((cert v).owned[p.1.1]'p.1.2).fwd else
              ((cert v).owned[p.1.1]'p.1.2).bwd).faceIdx = 0 then 1 else 0
      from fun p ↦ by simp only [eDart, Equiv.ofBijective_apply, howned_rec]]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    dsimp only [faceRootWeight]
    have hlist_sum : ∀ L : List (OwnedEdgeRec P A),
        (L.map fun e ↦
          (if e.fwd.faceIdx = 0 then 1 else 0) + (if e.bwd.faceIdx = 0 then 1 else 0)).sum =
        ∑ i : Fin L.length,
          ((if (L[i.1]'i.2).fwd.faceIdx = 0 then 1 else 0) +
           (if (L[i.1]'i.2).bwd.faceIdx = 0 then 1 else 0)) := fun L ↦ by
      rw [← List.sum_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
    exact (hlist_sum (cert v).owned).symm
  -- Apply Euler's formula to construct `M : PlanarMap G`!
  have heuler : TauCeti.dartEulerChar rot G.dartSymmPerm = 2 := by
    rw [SimpleGraph.dartEulerChar_eq_sum_sub_card_mul_right, horb_rot, horb_symm, hcard_dart]
    change (Fintype.card V : ℤ) + (∑ v : V, (cert v).owned.length : ℕ) +
        (TauCeti.orbitCount fPerm : ℤ) - (2 * ∑ v : V, (cert v).owned.length : ℕ) = 2
    rw [horb_face]
    let v₀ : V := Classical.arbitrary V
    have hV0 := hsumV v₀
    have hE0 := hsumE v₀
    have hF0 := hsumF v₀
    have heul0 := (hunpack v₀).2.2.2.2.2.2.2.2.2.2.2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hV0
    rw [hV0, hE0, hF0] at heul0
    omega
  let M : PlanarMap G := PlanarMap.ofDartEulerChar rot (fun d ↦ (hrotFun_spec d).1)
    hrot_sameCycle heuler
  let faceIdFn : Face M → ℕ × ℕ :=
    Quotient.lift (fun d : G.Dart ↦ (dRec d).faceId)
      fun d₁ d₂ hsc ↦ (hfPerm_sameCycle_inv hsc).1
  let faceDataFn : Face M → P :=
    Quotient.lift (fun d : G.Dart ↦ (dRec d).faceData)
      fun d₁ d₂ hsc ↦ (hfPerm_sameCycle_inv hsc).2.1
  have hfaceId_inj : Function.Injective faceIdFn := by
    intro f₁ f₂ hEq
    induction f₁ using Quotient.inductionOn with | _ d₁ =>
    induction f₂ using Quotient.inductionOn with | _ d₂ =>
    obtain ⟨r₁, ⟨hsc₁, h0₁⟩, _⟩ := horbit_unique_root d₁
    obtain ⟨r₂, ⟨hsc₂, h0₂⟩, _⟩ := horbit_unique_root d₂
    have hid_eq : (dRec r₁).faceId = (dRec r₂).faceId := by
      have h1 := (hfPerm_sameCycle_inv hsc₁).1
      have h2 := (hfPerm_sameCycle_inv hsc₂).1
      exact h1.symm.trans (hEq.trans h2)
    have hp1 := ((hface_step r₁).2.2.1).mp h0₁
    have hp2 := ((hface_step r₂).2.2.1).mp h0₂
    have hpair : (id r₁.fst, id r₁.snd) = (id r₂.fst, id r₂.snd) :=
      hp1.symm.trans (hid_eq.trans hp2)
    have hr_eq : r₁ = r₂ := SimpleGraph.Dart.ext _ _
      (Prod.ext (hid (congrArg Prod.fst hpair)) (hid (congrArg Prod.snd hpair)))
    exact Quotient.sound (hsc₁.trans (hr_eq ▸ hsc₂.symm))
  refine ⟨M, dRec, faceIdFn, faceDataFn, hrec_out, hrec_in,
    fun d ↦ ⟨(hrot_step d).1, (hrotFun_spec d).2.1, (hrotFun_spec d).2.2⟩,
    fun v d₁ d₂ h1 h2 hidx ↦ hrot_inj (h1.trans h2.symm) hidx,
    hfaceId_inj,
    fun d ↦ ⟨rfl, rfl, (hface_step d).1, (hface_step d).2.1,
      (hface_step d).2.2.2.2.2.2, (hface_step d).2.2.2.2.2.1⟩,
    fun f ↦ ?_, fun d ↦ (hface_step d).2.2.1, fun v ↦ by simpa using hsumV v⟩
  induction f using Quotient.inductionOn with | _ d =>
  obtain ⟨d₀, ⟨hsc, h0⟩, huniq⟩ := horbit_unique_root d
  refine ⟨d₀, ⟨Quotient.sound hsc.symm, h0⟩, ?_⟩
  rintro d₁ ⟨hf1, h1⟩
  exact huniq d₁ ⟨(Quotient.exact hf1).symm, h1⟩

end PlanarMapCertSound

end Papers.arxiv_2607_13677
