module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962, https://arxiv.org/abs/2607.24962. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24962.Basic
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Isomorphism Invariants and Distinctness of Metacyclic Central Digraphs

This module formalizes the isomorphism invariants of metacyclic central digraphs $G(k, c, w)$
arising from their partition into blocks and the block counts of vertices, proving that
isomorphic metacyclic central digraphs have unit multipliers with identical permutation cycle
types on $\mathbb{Z}/k\mathbb{Z}$ (and in particular equal multiplicative orders). As an explicit
application, we show that $G(8, 2, -1)$ and $G(8, 2, 5)$ are non-isomorphic central digraphs
despite sharing both $k = 8$ and $c = 2$.

## Main declarations

- `Papers.arxiv_2607_24962.mulPerm`: permutation of `ZMod k` given by left multiplication by a
  unit `w : (ZMod k)ˣ`.
- `Papers.arxiv_2607_24962.mulPermHom`: injective group homomorphism
  `(ZMod k)ˣ →* Equiv.Perm (ZMod k)`.
- `Papers.arxiv_2607_24962.metacyclicBlock`: the block of vertices `(p, j)` sharing first
  coordinate `p`, characterized as the out-neighborhood of the idempotent `(p, 0)`.
- `Papers.arxiv_2607_24962.blockCount`: the number of distinct block numbers occurring among
  the out-neighbors of a vertex `u`, shown to be preserved by digraph isomorphisms and equal to
  `Function.minimalPeriod (mulPerm w) u.2` when `orderOf w ∣ k`.
- `Papers.arxiv_2607_24962.fullCycleType_mulPerm_eq_of_iso` and
  `Papers.arxiv_2607_24962.cycleType_and_orderOf_eq_of_iso`: isomorphic metacyclic central
  digraphs have unit multipliers of the same full cycle type, cycle type, and multiplicative
  order.
- `Papers.arxiv_2607_24962.not_nonempty_iso_eight_negOne_five`: explicit non-isomorphism
  $G(8, 2, -1) \not\cong G(8, 2, 5)$.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Lines 115–119, Theorem `\label{thm:DistinctGraphs}`: `mulPerm`,
    `fullCycleType_mulPerm_eq_of_iso`, `cycleType_and_orderOf_eq_of_iso`.
  - Line 121 (non-isomorphic parameter example): `unitFiveModEight`, `orderOf_neg_one_mod_eight`,
    `orderOf_unitFiveModEight`, `mulPerm_unitFiveModEight_eq`, `mulPerm_neg_one_mod_eight_eq`,
    `cycleType_mulPerm_neg_one_ne_five`, `not_nonempty_iso_eight_negOne_five`.
  - Lines 250–256 (proof of Theorem `\label{thm:DistinctGraphs}`): `metacyclicBlock`,
    `blockCount`, `blockCount_map_iso`, `blockCount_eq_minimalPeriod`, `blockCountMultiset`,
    `count_blockCountMultiset_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_24962

section MulPerm

/-- Left multiplication by a unit `w : (ZMod k)ˣ` viewed as a permutation of `ZMod k`. -/
def mulPerm {k : ℕ} (w : (ZMod k)ˣ) : Equiv.Perm (ZMod k) :=
  Units.mulLeft w

lemma mulPerm_def {k : ℕ} (w : (ZMod k)ˣ) :
    mulPerm w = Units.mulLeft w := by
  rfl

@[simp]
theorem mulPerm_apply {k : ℕ} (w : (ZMod k)ˣ) (x : ZMod k) :
    mulPerm w x = (w : ZMod k) * x := by
  rfl

@[simp]
theorem mulPerm_symm_apply {k : ℕ} (w : (ZMod k)ˣ) (x : ZMod k) :
    (mulPerm w).symm x = ((w⁻¹ : (ZMod k)ˣ) : ZMod k) * x := by
  rfl

theorem mulPerm_symm {k : ℕ} (w : (ZMod k)ˣ) :
    (mulPerm w).symm = mulPerm w⁻¹ := by
  rfl

/-- The group homomorphism sending each unit `w : (ZMod k)ˣ` to left multiplication `mulPerm w`
on `ZMod k`. -/
def mulPermHom (k : ℕ) : (ZMod k)ˣ →* Equiv.Perm (ZMod k) where
  toFun := mulPerm
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

lemma mulPermHom_def (k : ℕ) :
    (mulPermHom k : (ZMod k)ˣ → Equiv.Perm (ZMod k)) = mulPerm := by
  rfl

@[simp]
theorem mulPermHom_apply {k : ℕ} (w : (ZMod k)ˣ) :
    mulPermHom k w = mulPerm w := by
  rfl

/-- The unit-multiplication action `(ZMod k)ˣ →* Equiv.Perm (ZMod k)` is faithful. -/
theorem mulPermHom_injective (k : ℕ) : Function.Injective (mulPermHom k) := by
  intro u v huv
  have h1 : mulPerm u 1 = mulPerm v 1 := DFunLike.congr_fun huv 1
  simp only [mulPerm_apply, mul_one] at h1
  exact Units.ext h1

@[simp]
theorem orderOf_mulPerm {k : ℕ} (w : (ZMod k)ˣ) :
    orderOf (mulPerm w) = orderOf w := by
  simpa using orderOf_injective (mulPermHom k) (mulPermHom_injective k) w

@[simp]
theorem mulPerm_pow_apply {k : ℕ} (w : (ZMod k)ˣ) (n : ℕ) (x : ZMod k) :
    (mulPerm w ^ n) x = ((w ^ n : (ZMod k)ˣ) : ZMod k) * x := by
  have h : mulPerm w ^ n = mulPerm (w ^ n) := by
    simpa using ((mulPermHom k).map_pow w n).symm
  rw [h, mulPerm_apply]

@[simp]
theorem mulPerm_zpow_apply {k : ℕ} (w : (ZMod k)ˣ) (n : ℤ) (x : ZMod k) :
    (mulPerm w ^ n) x = ((w ^ n : (ZMod k)ˣ) : ZMod k) * x := by
  have h : mulPerm w ^ n = mulPerm (w ^ n) := by
    simpa using ((mulPermHom k).map_zpow w n).symm
  rw [h, mulPerm_apply]

end MulPerm

section BlocksAndBlockCounts

/-- A digraph isomorphism between metacyclic central digraphs preserves and reflects the
idempotent condition `u.2 = 0`. -/
theorem iso_snd_eq_zero_iff {k : ℕ} {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (u : ZMod k × ZMod k) :
    (φ u).2 = 0 ↔ u.2 = 0 := by
  rw [← metacyclicCentralDigraph_adj_self_iff (w := w₂),
    ← metacyclicCentralDigraph_adj_self_iff (w := w₁), φ.map_rel_iff]

@[simp]
theorem iso_idempotent_snd {k : ℕ} {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (p : ZMod k) :
    (φ (p, 0)).2 = 0 :=
  (iso_snd_eq_zero_iff φ (p, 0)).mpr rfl

theorem iso_idempotent_eq {k : ℕ} {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (p : ZMod k) :
    φ (p, 0) = ((φ (p, 0)).1, 0) :=
  Prod.ext rfl (iso_idempotent_snd φ p)

/-- A digraph isomorphism carries vertices with block number `p` to vertices with block number
`(φ (p, 0)).1`. -/
theorem iso_fst_eq_iff {k : ℕ} {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (p : ZMod k) (v : ZMod k × ZMod k) :
    (φ v).1 = (φ (p, 0)).1 ↔ v.1 = p := by
  rw [← metacyclicCentralDigraph_adj_idempotent_iff (w := w₂), ← iso_idempotent_eq φ p,
    φ.map_rel_iff, metacyclicCentralDigraph_adj_idempotent_iff]

private def isoIdempotentPerm {k : ℕ} {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂)) :
    Equiv.Perm (ZMod k) where
  toFun p := (φ (p, 0)).1
  invFun q := (φ.symm (q, 0)).1
  left_inv p := by
    have h : φ.symm ((φ (p, 0)).1, 0) = (p, 0) := by
      rw [← iso_idempotent_eq φ p, φ.symm_apply_apply]
    exact congrArg Prod.fst h
  right_inv q := by
    have h : φ ((φ.symm (q, 0)).1, 0) = (q, 0) := by
      rw [← iso_idempotent_eq φ.symm q, φ.apply_symm_apply]
    exact congrArg Prod.fst h

/-- The `p`-th block of `metacyclicCentralDigraph k w`, consisting of all vertices `(p, j)` with
block number `p` (equivalently, the idempotent `(p, 0)` together with all of its out-neighbors). -/
def metacyclicBlock {k : ℕ} [NeZero k] (p : ZMod k) : Finset (ZMod k × ZMod k) :=
  Finset.univ.filter (fun v ↦ v.1 = p)

lemma metacyclicBlock_def {k : ℕ} [NeZero k] (p : ZMod k) :
    metacyclicBlock p = Finset.univ.filter (fun v ↦ v.1 = p) := by
  rfl

@[simp]
theorem mem_metacyclicBlock {k : ℕ} [NeZero k] {p : ZMod k} {v : ZMod k × ZMod k} :
    v ∈ metacyclicBlock p ↔ v.1 = p := by
  simp [metacyclicBlock_def]

/-- Membership in `metacyclicBlock p` is equivalent to receiving a directed edge from the
idempotent vertex `(p, 0)`. -/
theorem mem_metacyclicBlock_iff_adj_idempotent {k : ℕ} [NeZero k] (w : (ZMod k)ˣ)
    (p : ZMod k) (v : ZMod k × ZMod k) :
    v ∈ metacyclicBlock p ↔ (metacyclicCentralDigraph k w).Adj (p, 0) v := by
  rw [mem_metacyclicBlock, metacyclicCentralDigraph_adj_idempotent_iff]

/-- As a set of vertices, `metacyclicBlock p` is the out-neighborhood of the idempotent
`(p, 0)`. -/
theorem coe_metacyclicBlock_eq_outNeighborSet {k : ℕ} [NeZero k] (w : (ZMod k)ˣ)
    (p : ZMod k) :
    (metacyclicBlock p : Set (ZMod k × ZMod k)) =
      (metacyclicCentralDigraph k w).outNeighborSet (p, 0) := by
  ext v
  simp [Digraph.mem_outNeighborSet_iff]

/-- Parametrization of `metacyclicBlock p` by the index coordinate `j : ZMod k`. -/
theorem map_mk_univ_eq_metacyclicBlock {k : ℕ} [NeZero k] (p : ZMod k) :
    (Finset.univ : Finset (ZMod k)).map ⟨fun j ↦ (p, j), Prod.mk_right_injective p⟩ =
      metacyclicBlock p := by
  ext ⟨q, j⟩
  simp [eq_comm]

/-- Every digraph isomorphism between metacyclic central digraphs maps the block
`metacyclicBlock p` bijectively onto `metacyclicBlock (φ (p, 0)).1`. -/
theorem map_iso_metacyclicBlock {k : ℕ} [NeZero k] {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (p : ZMod k) :
    (metacyclicBlock p).map φ.toEquiv.toEmbedding = metacyclicBlock (φ (p, 0)).1 := by
  ext u
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, mem_metacyclicBlock]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    exact (iso_fst_eq_iff φ v.1 v).mpr rfl
  · intro hu
    refine ⟨φ.symm u, ?_, φ.apply_symm_apply u⟩
    exact (iso_fst_eq_iff φ p (φ.symm u)).mp (by simpa [φ.apply_symm_apply] using hu)

/-- The *block count* of a vertex `u = (p, i)` in `metacyclicCentralDigraph k w`: the number of
distinct block numbers `p + w^j * i` occurring among the out-neighbors of `u`. -/
def blockCount {k : ℕ} [NeZero k] (w : (ZMod k)ˣ) (u : ZMod k × ZMod k) : ℕ :=
  (Finset.univ.image (fun j : ZMod k ↦ u.1 + unitZModPow w j * u.2)).card

lemma blockCount_def {k : ℕ} [NeZero k] (w : (ZMod k)ˣ) (u : ZMod k × ZMod k) :
    blockCount w u =
      (Finset.univ.image (fun j : ZMod k ↦ u.1 + unitZModPow w j * u.2)).card := by
  rfl

private lemma mem_outBlockFinset_iff {k : ℕ} [NeZero k] (w : (ZMod k)ˣ)
    (u : ZMod k × ZMod k) (q : ZMod k) :
    q ∈ Finset.univ.image (fun j : ZMod k ↦ u.1 + unitZModPow w j * u.2) ↔
      ∃ v : ZMod k × ZMod k,
        (metacyclicCentralDigraph k w).Adj u v ∧
          (metacyclicCentralDigraph k w).Adj (q, 0) v := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(u.1 + unitZModPow w j * u.2, j), ?_, ?_⟩
    · rw [metacyclicCentralDigraph_adj]
    · rw [metacyclicCentralDigraph_adj_idempotent_iff]
  · rintro ⟨⟨q', j⟩, h1, h2⟩
    rw [metacyclicCentralDigraph_adj] at h1
    rw [metacyclicCentralDigraph_adj_idempotent_iff] at h2
    exact ⟨j, h1.symm.trans h2⟩

/-- Digraph isomorphisms between metacyclic central digraphs preserve the block count of every
vertex. -/
theorem blockCount_map_iso {k : ℕ} [NeZero k] {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (u : ZMod k × ZMod k) :
    blockCount w₂ (φ u) = blockCount w₁ u := by
  rw [blockCount_def, blockCount_def]
  have himg :
      Finset.univ.image (fun j : ZMod k ↦ (φ u).1 + unitZModPow w₂ j * (φ u).2) =
        (Finset.univ.image (fun j : ZMod k ↦ u.1 + unitZModPow w₁ j * u.2)).map
          (isoIdempotentPerm φ).toEmbedding := by
    ext q'
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hq'
      rw [mem_outBlockFinset_iff] at hq'
      obtain ⟨v', hv'1, hv'2⟩ := hq'
      refine ⟨(isoIdempotentPerm φ).symm q', ?_, (isoIdempotentPerm φ).apply_symm_apply q'⟩
      rw [mem_outBlockFinset_iff]
      refine ⟨φ.symm v', ?_, ?_⟩
      · exact (φ.map_rel_iff (a := u) (b := φ.symm v')).mp (by simpa using hv'1)
      · have hq0 : φ ((isoIdempotentPerm φ).symm q', 0) = (q', 0) := by
          change φ ((φ.symm (q', 0)).1, 0) = (q', 0)
          rw [← iso_idempotent_eq φ.symm q', φ.apply_symm_apply]
        exact (φ.map_rel_iff (a := ((isoIdempotentPerm φ).symm q', 0))
          (b := φ.symm v')).mp (by simpa [hq0] using hv'2)
    · rintro ⟨q, hq, rfl⟩
      rw [mem_outBlockFinset_iff] at hq ⊢
      obtain ⟨v, hv1, hv2⟩ := hq
      refine ⟨φ v, φ.map_rel_iff.mpr hv1, ?_⟩
      change (metacyclicCentralDigraph k w₂).Adj ((φ (q, 0)).1, 0) (φ v)
      rw [← iso_idempotent_eq φ q]
      exact φ.map_rel_iff.mpr hv2
  rw [himg, Finset.card_map]

/-- When `orderOf w ∣ k`, the block count of any vertex `u = (p, i)` equals the cycle length
(minimal period) of its index `i` under multiplication by `w`. -/
theorem blockCount_eq_minimalPeriod {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (u : ZMod k × ZMod k) :
    blockCount w u = Function.minimalPeriod (mulPerm w) u.2 := by
  rw [blockCount_def]
  let t : Finset (ZMod k) := Finset.univ.image (fun j : ZMod k ↦ unitZModPow w j * u.2)
  have hshift :
      Finset.univ.image (fun j : ZMod k ↦ u.1 + unitZModPow w j * u.2) =
        t.image (fun y ↦ u.1 + y) := by
    simp [t, Finset.image_image, Function.comp_def]
  rw [hshift, Finset.card_image_of_injective _ (add_right_injective u.1),
    ← Set.ncard_coe_finset, ← Equiv.Perm.ncard_setOf_sameCycle (mulPerm w) u.2]
  congr 1
  ext y
  simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(j.val : ℤ), ?_⟩
    rw [mulPerm_zpow_apply, zpow_natCast, ← unitZModPow_def]
  · rintro ⟨n, rfl⟩
    refine ⟨(n : ZMod k), ?_⟩
    rw [mulPerm_zpow_apply, unitZModPow_eq_zpow hw n]

/-- The multiset of block counts across all vertices in `metacyclicBlock p`. -/
def blockCountMultiset {k : ℕ} [NeZero k] (w : (ZMod k)ˣ) (p : ZMod k) : Multiset ℕ :=
  (metacyclicBlock p).val.map (blockCount w)

lemma blockCountMultiset_def {k : ℕ} [NeZero k] (w : (ZMod k)ˣ) (p : ZMod k) :
    blockCountMultiset w p = (metacyclicBlock p).val.map (blockCount w) := by
  rfl

/-- Any digraph isomorphism preserves the multiset of block counts of blocks, carrying the list
on `metacyclicBlock p` to the list on `metacyclicBlock (φ (p, 0)).1`. -/
theorem blockCountMultiset_map_iso {k : ℕ} [NeZero k] {w₁ w₂ : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))
    (p : ZMod k) :
    blockCountMultiset w₂ (φ (p, 0)).1 = blockCountMultiset w₁ p := by
  rw [blockCountMultiset_def, ← map_iso_metacyclicBlock φ p, Finset.map_val, Multiset.map_map,
    blockCountMultiset_def]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  exact blockCount_map_iso φ v

private lemma card_filter_minimalPeriod_eq {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (l : ℕ) :
    (Finset.univ.filter (fun x : α ↦ Function.minimalPeriod σ x = l)).card =
      l * (σ.fullCycleType.count l) := by
  classical
  let m : α → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
  have hm : ∀ x y : α, σ.SameCycle x y ↔ m x = m y :=
    fun x y ↦ (@Quotient.eq α (Equiv.Perm.SameCycle.setoid σ) x y).symm
  have hfiber_card : ∀ x : α,
      (Finset.univ.filter (fun y : α ↦ m y = m x)).card = Function.minimalPeriod σ x := by
    intro x
    rw [← Set.ncard_coe_finset, ← Equiv.Perm.ncard_setOf_sameCycle σ x]
    congr 1
    ext y
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      ← hm]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  let C : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    (Finset.univ.image m).filter (fun c ↦ (Finset.univ.filter (fun y : α ↦ m y = c)).card = l)
  have hpart :
      Finset.univ.filter (fun x : α ↦ Function.minimalPeriod σ x = l) =
        C.biUnion (fun c ↦ Finset.univ.filter (fun y : α ↦ m y = c)) := by
    ext x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro hx
      exact ⟨m x, ⟨⟨x, rfl⟩, (hfiber_card x).trans hx⟩, rfl⟩
    · rintro ⟨c, ⟨_, hc⟩, rfl⟩
      exact (hfiber_card x).symm.trans hc
  have hdisj :
      (C : Set (Quotient (Equiv.Perm.SameCycle.setoid σ))).PairwiseDisjoint
        (fun c ↦ Finset.univ.filter (fun y : α ↦ m y = c)) := by
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    exact hne (hy₁.symm.trans hy₂)
  have hcard :
      (Finset.univ.filter (fun x : α ↦ Function.minimalPeriod σ x = l)).card = l * C.card := by
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ c ∈ C, (Finset.univ.filter (fun y : α ↦ m y = c)).card = ∑ _ ∈ C, l :=
      Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount : σ.fullCycleType.count l = C.card := by
    rw [Equiv.Perm.fullCycleType_eq_map_card_filter σ m hm, Multiset.count_map,
      ← Finset.filter_val, ← Finset.card_def]
    congr 1
    ext c
    simp [C, eq_comm]
  rw [hcard, hcount]

/-- In any block `metacyclicBlock p` of `metacyclicCentralDigraph k w` (with `orderOf w ∣ k`),
the multiplicity of `l` in `blockCountMultiset w p` is `l` times the number of cycles of length
`l` in the full cycle type of `mulPerm w`. -/
theorem count_blockCountMultiset_eq {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (p : ZMod k) (l : ℕ) :
    (blockCountMultiset w p).count l = l * ((mulPerm w).fullCycleType.count l) := by
  rw [blockCountMultiset_def, ← map_mk_univ_eq_metacyclicBlock p, Finset.map_val,
    Multiset.map_map, Function.Embedding.coeFn_mk]
  have hmap :
      (Finset.univ : Finset (ZMod k)).val.map
          (blockCount w ∘ fun j : ZMod k ↦ (p, j)) =
        (Finset.univ : Finset (ZMod k)).val.map (Function.minimalPeriod (mulPerm w)) := by
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    exact blockCount_eq_minimalPeriod hw (p, j)
  rw [hmap, Multiset.count_map, ← card_filter_minimalPeriod_eq (mulPerm w) l,
    Finset.card_def, Finset.filter_val]
  congr 2
  ext j
  exact eq_comm

/-- For every positive cycle length `l`, the number of cycles of length `l` of `mulPerm w`
(including fixed points for `l = 1`) equals the multiplicity of `l` in `blockCountMultiset w p`
divided by `l`. -/
theorem count_fullCycleType_mulPerm_eq_div {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hw : orderOf w ∣ k) (p : ZMod k) {l : ℕ} (hl : 0 < l) :
    (mulPerm w).fullCycleType.count l = (blockCountMultiset w p).count l / l := by
  rw [count_blockCountMultiset_eq hw p l, Nat.mul_div_right _ hl]

end BlocksAndBlockCounts

section DistinctGraphs

/-- Any digraph isomorphism between `metacyclicCentralDigraph k w₁` and
`metacyclicCentralDigraph k w₂` (with `0 < k`, `orderOf w₁ ∣ k`, and `orderOf w₂ ∣ k`) forces
left multiplication by `w₁` and by `w₂` on `ZMod k` to have the same full cycle type (including
fixed points). -/
theorem fullCycleType_mulPerm_eq_of_iso {k : ℕ} [NeZero k] {w₁ w₂ : (ZMod k)ˣ}
    (hw₁ : orderOf w₁ ∣ k) (hw₂ : orderOf w₂ ∣ k)
    (φ : (metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂)) :
    (mulPerm w₁).fullCycleType = (mulPerm w₂).fullCycleType := by
  rw [Multiset.ext]
  intro l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h₁ : 0 ∉ (mulPerm w₁).fullCycleType :=
      fun h ↦ (Equiv.Perm.pos_of_mem_fullCycleType h).ne' rfl
    have h₂ : 0 ∉ (mulPerm w₂).fullCycleType :=
      fun h ↦ (Equiv.Perm.pos_of_mem_fullCycleType h).ne' rfl
    rw [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
  · rw [count_fullCycleType_mulPerm_eq_div hw₁ 0 hl,
      count_fullCycleType_mulPerm_eq_div hw₂ (φ (0, 0)).1 hl,
      blockCountMultiset_map_iso φ 0]

/-- If `G(k, c₁, w₁)` and `G(k, c₂, w₂)` are isomorphic metacyclic central digraphs, then
multiplication by `w₁` and multiplication by `w₂` on `ZMod k` have the same cycle type, and in
particular `w₁` and `w₂` have the same multiplicative order (`c₁ = c₂`). -/
theorem cycleType_and_orderOf_eq_of_iso {k : ℕ} [NeZero k] {w₁ w₂ : (ZMod k)ˣ}
    (hw₁ : orderOf w₁ ∣ k) (hw₂ : orderOf w₂ ∣ k)
    (hiso : Nonempty ((metacyclicCentralDigraph k w₁).Iso (metacyclicCentralDigraph k w₂))) :
    (mulPerm w₁).cycleType = (mulPerm w₂).cycleType ∧ orderOf w₁ = orderOf w₂ := by
  obtain ⟨φ⟩ := hiso
  have hfull := fullCycleType_mulPerm_eq_of_iso hw₁ hw₂ φ
  have hcyc : (mulPerm w₁).cycleType = (mulPerm w₂).cycleType := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      ← Equiv.Perm.filter_fullCycleType_eq_cycleType, hfull]
  refine ⟨hcyc, ?_⟩
  rw [← orderOf_mulPerm w₁, ← orderOf_mulPerm w₂, ← Equiv.Perm.lcm_cycleType,
    ← Equiv.Perm.lcm_cycleType, hcyc]

end DistinctGraphs

section NonIsomorphicExample

/-- The unit `5` in `(ZMod 8)ˣ` (satisfying `5 * 5 = 1` modulo `8`). -/
def unitFiveModEight : (ZMod 8)ˣ :=
  Units.mkOfMulEqOne 5 5 (by decide)

lemma unitFiveModEight_def :
    unitFiveModEight = Units.mkOfMulEqOne 5 5 (by decide) := by
  rfl

@[simp]
theorem val_unitFiveModEight : (unitFiveModEight : ZMod 8) = 5 := by
  rfl

/-- The unit `-1` in `(ZMod 8)ˣ` has multiplicative order `2`. -/
theorem orderOf_neg_one_mod_eight : orderOf (-1 : (ZMod 8)ˣ) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- The unit `5` in `(ZMod 8)ˣ` has multiplicative order `2`. -/
theorem orderOf_unitFiveModEight : orderOf unitFiveModEight = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- Multiplication by `5` permutes `ZMod 8` as the product of disjoint transpositions
`(1 5)(3 7)`. -/
theorem mulPerm_unitFiveModEight_eq :
    mulPerm unitFiveModEight = Equiv.swap (1 : ZMod 8) 5 * Equiv.swap (3 : ZMod 8) 7 := by
  decide

/-- Multiplication by `-1` permutes `ZMod 8` as the product of disjoint transpositions
`(1 7)(2 6)(3 5)`. -/
theorem mulPerm_neg_one_mod_eight_eq :
    mulPerm (-1 : (ZMod 8)ˣ) =
      Equiv.swap (1 : ZMod 8) 7 * Equiv.swap (2 : ZMod 8) 6 * Equiv.swap (3 : ZMod 8) 5 := by
  decide

private lemma cycleType_eq_replicate_two_of_orderOf_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hord : orderOf σ = 2) :
    σ.cycleType = Multiset.replicate (σ.support.card / 2) 2 := by
  have hall : ∀ n ∈ σ.cycleType, n = 2 := by
    intro n hn
    have h2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
    have hdvd : n ∣ 2 := hord ▸ Equiv.Perm.dvd_of_mem_cycleType hn
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hsum : σ.support.card = Multiset.card σ.cycleType * 2 := by
    calc
      σ.support.card = σ.cycleType.sum := σ.sum_cycleType.symm
      _ = (Multiset.replicate (Multiset.card σ.cycleType) 2).sum := congrArg Multiset.sum hrep
      _ = Multiset.card σ.cycleType * 2 := by simp
  rw [hsum, Nat.mul_div_cancel _ (by decide)]
  exact hrep

/-- Multiplication by `5` on `ZMod 8` has cycle type `{2, 2}`. -/
theorem cycleType_mulPerm_unitFiveModEight :
    (mulPerm unitFiveModEight).cycleType = {2, 2} := by
  have hord : orderOf (mulPerm unitFiveModEight) = 2 := by
    rw [orderOf_mulPerm, orderOf_unitFiveModEight]
  have hcard : (mulPerm unitFiveModEight).support.card = 4 := by decide
  rw [cycleType_eq_replicate_two_of_orderOf_eq_two hord, hcard]
  rfl

/-- Multiplication by `-1` on `ZMod 8` has cycle type `{2, 2, 2}`. -/
theorem cycleType_mulPerm_neg_one_mod_eight :
    (mulPerm (-1 : (ZMod 8)ˣ)).cycleType = {2, 2, 2} := by
  have hord : orderOf (mulPerm (-1 : (ZMod 8)ˣ)) = 2 := by
    rw [orderOf_mulPerm, orderOf_neg_one_mod_eight]
  have hcard : (mulPerm (-1 : (ZMod 8)ˣ)).support.card = 6 := by decide
  rw [cycleType_eq_replicate_two_of_orderOf_eq_two hord, hcard]
  rfl

/-- Multiplication by `-1` and multiplication by `5` on `ZMod 8` have distinct cycle types. -/
theorem cycleType_mulPerm_neg_one_ne_five :
    (mulPerm (-1 : (ZMod 8)ˣ)).cycleType ≠ (mulPerm unitFiveModEight).cycleType := by
  rw [cycleType_mulPerm_neg_one_mod_eight, cycleType_mulPerm_unitFiveModEight]
  intro h
  have hcard := congrArg Multiset.card h
  norm_num at hcard

/-- The metacyclic central digraphs $G(8, 2, -1)$ and $G(8, 2, 5)$ are non-isomorphic, showing
that the parameters `k` and `c = orderOf w` do not determine $G(k, c, w)$ up to isomorphism. -/
theorem not_nonempty_iso_eight_negOne_five :
    ¬ Nonempty
      ((metacyclicCentralDigraph 8 (-1)).Iso (metacyclicCentralDigraph 8 unitFiveModEight)) := by
  intro hiso
  have hw₁ : orderOf (-1 : (ZMod 8)ˣ) ∣ 8 := by
    rw [orderOf_neg_one_mod_eight]
    decide
  have hw₂ : orderOf unitFiveModEight ∣ 8 := by
    rw [orderOf_unitFiveModEight]
    decide
  exact cycleType_mulPerm_neg_one_ne_five (cycleType_and_orderOf_eq_of_iso hw₁ hw₂ hiso).1

end NonIsomorphicExample

end Papers.arxiv_2607_24962
