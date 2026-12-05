module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.FVector
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Core Combinatorial Definitions for Sumsets of $f$-Vectors

This module establishes the foundational combinatorial objects for the formalization of
Jan Snellman's paper *"Hilbert functions over the exterior algebra and $f$-vectors in higher
rank II: Generalizing Linusson's count to sumsets of $f$-vectors"* (`arXiv:2610.14985`):
$f$-vectors of order ideals of $\mathcal{P}([p])$ in $\mathbb{Z}^{(\mathbb{Z})}$, truncated and
untruncated families $\mathcal{F}_n^{(p)}$ and $\mathcal{F}_n$, proper families $S_n^{(p)}$ and
$S_n$, degree shifts $\mathrm{shift}^d$, sumsets $\mathrm{FF}^{(p)}(n; \boldsymbol{d})$ and
$\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})$, the statistics $\mathrm{indeg}$ and
$\mathrm{top}$, the binomial box $\mathcal{B}_n$ and Alexander duality map $D_n$, Linusson's
counts $F^p(m)$ and $E^p(m, k)$, the joint-distribution table $A_n^{(p)}[\tau][\rho]$, and
chained tuples $\mathrm{CT}^{(p)}(n; \boldsymbol{d})$ and
$\mathrm{CT}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})$.

## Main declarations

- `fVec`, `fullSkeleton`, `FSet`, `FSetGenInt`, `FSetGen`, `SProperGen`, `SProper`:
  $f$-vectors on `LowerSet (Finset (Fin p))` via `LowerSet.faceCount`, truncated/untruncated
  and proper sets.
- `shift`, `sumsetMap`, `FFSetGen`, `FFSet`, `FFProperGen`, `FFProper`:
  degree shifts and sumsets.
- `indegStat`, `topStat`, `indegStat_le_topStat_add_one`: the two statistics and their bound.
- `IsInBinomialBox`, `binomialBox`, `dualOrderIdeal`, `dualBoxMap`: the binomial box and
  Alexander duality.
- `linussonF`, `linussonE`, `jointDistGen`, `jointDist`: Linusson's counts and the joint
  distribution $A_n^{(p)}[\tau][\rho]$.
- `IsChainedGen`, `CTSetGen`, `CTSet`, `CTProperGen`, `CTProper`: chained and proper-chained
  tuples.

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (`eq:def-Fn`, `eq:def-Sn`, `eq:def-shift`, `eq:def-FF`, `eq:def-FFpr`):
  `fVec`, `FSet`, `SProper`, `shift`, `sumsetMap`, `FFSet`, `FFProper`.
-  (`eq:E-minus-two`): `FSetGenInt`, `linussonF`, `linussonE`.
-  (`eq:def-indeg`, `eq:def-top`, `eq:indeg-le-top`):
  `indegStat`, `topStat`, `indegStat_le_topStat_add_one`.
-  (`eq:def-A`, `eq:def-A-range`): `jointDistGen`, `jointDist`.
-  (`eq:def-alexander-dual`, `eq:binomial-box`, `eq:def-D`):
  `dualOrderIdeal`, `IsInBinomialBox`, `binomialBox`, `dualBoxMap`.
-  (`eq:chaining-condition`, `eq:chained-set`):
  `IsChainedGen`, `CTSetGen`, `CTSet`, `CTProperGen`, `CTProper`.
- , : `FSetGen`, `SProperGen`, `FFSetGen`,
  `FFProperGen`.
-/

public section

namespace Papers.arxiv_2610_14985

/-! ### $f$-Vectors of Order Ideals -/

/-- The $f$-vector of an order ideal `Δ : LowerSet (Finset (Fin p))`, viewed as a finitely
supported function `ℤ →₀ ℤ` whose coordinate at `j : ℕ` is `Δ.faceCount j` and `0` for `j < 0`. -/
noncomputable def fVec {p : ℕ} (Δ : LowerSet (Finset (Fin p))) : ℤ →₀ ℤ :=
  Finsupp.onFinset
    ((Finset.range (p + 1)).image (Nat.cast : ℕ → ℤ))
    (fun j ↦ if 0 ≤ j then (Δ.faceCount j.toNat : ℤ) else 0)
    (fun j hj ↦ by
      simp only [Finset.mem_image, Finset.mem_range]
      split_ifs at hj with h0
      · refine ⟨j.toNat, ?_, Int.toNat_of_nonneg h0⟩
        by_contra hge
        have hgt : p < j.toNat := by omega
        have hzero : Δ.faceCount j.toNat = 0 := by
          rw [LowerSet.faceCount_def, Finset.card_eq_zero]
          ext σ
          simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
          intro _ hcard
          have hle : σ.card ≤ p := by simpa using Finset.card_le_univ σ
          omega
        exact hj (by simp [hzero])
      · exact absurd rfl hj)

/-- Evaluation formula for `fVec`. -/
lemma fVec_apply {p : ℕ} (Δ : LowerSet (Finset (Fin p))) (j : ℤ) :
    fVec Δ j = if 0 ≤ j then (Δ.faceCount j.toNat : ℤ) else 0 := by rfl

@[simp]
lemma fVec_apply_natCast {p : ℕ} (Δ : LowerSet (Finset (Fin p))) (j : ℕ) :
    fVec Δ (j : ℤ) = (Δ.faceCount j : ℤ) := by
  simp [fVec_apply]

@[simp]
lemma fVec_apply_of_neg {p : ℕ} (Δ : LowerSet (Finset (Fin p))) {j : ℤ} (hj : j < 0) :
    fVec Δ j = 0 := by
  rw [fVec_apply, ite_eq_right_iff]
  intro h; omega

/-- Every $f$-vector of an order ideal on `Fin p` vanishes above degree `p`. -/
lemma fVec_apply_of_gt {p : ℕ} (Δ : LowerSet (Finset (Fin p))) {j : ℤ} (hj : (p : ℤ) < j) :
    fVec Δ j = 0 := by
  rw [fVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have hgt : p < j.toNat := by omega
  have hzero : Δ.faceCount j.toNat = 0 := by
    rw [LowerSet.faceCount_def, Finset.card_eq_zero]
    ext σ
    simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
    intro _ hcard
    have hle : σ.card ≤ p := by simpa using Finset.card_le_univ σ
    omega
  simp [hzero]

/-- Coordinates of `fVec Δ` are nonnegative. -/
lemma fVec_nonneg {p : ℕ} (Δ : LowerSet (Finset (Fin p))) (j : ℤ) : 0 ≤ fVec Δ j := by
  rw [fVec_apply]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Every coordinate `j : ℕ` of `fVec Δ` is bounded above by `p.choose j`. -/
lemma fVec_le_choose {p : ℕ} (Δ : LowerSet (Finset (Fin p))) (j : ℕ) :
    fVec Δ (j : ℤ) ≤ (p.choose j : ℤ) := by
  rw [fVec_apply_natCast]
  exact_mod_cast (LowerSet.faceCount_mono (le_top : Δ ≤ ⊤) j).trans_eq (by simp)

@[simp]
lemma fVec_bot (p : ℕ) : fVec (⊥ : LowerSet (Finset (Fin p))) = 0 := by
  ext j
  rw [fVec_apply]
  split_ifs <;> simp

/-- The $f$-vector of the full simplex `⊤ : LowerSet (Finset (Fin p))` equals `p.choose j` at
every nonnegative degree `j`. -/
lemma fVec_top_apply_natCast (p j : ℕ) :
    fVec (⊤ : LowerSet (Finset (Fin p))) (j : ℤ) = (p.choose j : ℤ) := by
  simp

/-- The $f$-vector of the empty-face complex `LowerSet.Iic ∅` has `1` in degree `0` and `0`
elsewhere. -/
lemma fVec_Iic_empty_apply (p : ℕ) (j : ℤ) :
    fVec (LowerSet.Iic (∅ : Finset (Fin p))) j = if j = 0 then 1 else 0 := by
  rw [fVec_apply]
  split_ifs with h0 hj hj
  · subst hj; simp
  · have hpos : 0 < j.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hpos]
  · omega
  · rfl

/-- The full `m`-skeleton of the simplex on `Fin p`, containing all subsets of cardinality `≤ m`. -/
def fullSkeleton (p m : ℕ) : LowerSet (Finset (Fin p)) :=
  ⟨{σ : Finset (Fin p) | σ.card ≤ m},
    fun _ _ hle hσ ↦ (Finset.card_le_card hle).trans hσ⟩

@[simp]
lemma mem_fullSkeleton_iff {p m : ℕ} {σ : Finset (Fin p)} :
    σ ∈ fullSkeleton p m ↔ σ.card ≤ m := by rfl

/-- Face counts of `fullSkeleton p m`: `p.choose j` for `j ≤ m` and `0` for `j > m`. -/
lemma faceCount_fullSkeleton (p m j : ℕ) :
    (fullSkeleton p m).faceCount j = if j ≤ m then p.choose j else 0 := by
  rw [LowerSet.faceCount_def]
  split_ifs with hjm
  · have heq : (fullSkeleton p m).facesOfCard j =
        (Finset.univ : Finset (Fin p)).powersetCard j := by
      ext σ
      simp only [LowerSet.mem_facesOfCard, mem_fullSkeleton_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjm, h⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have heq : (fullSkeleton p m).facesOfCard j = ∅ := by
      ext σ
      simp only [LowerSet.mem_facesOfCard, mem_fullSkeleton_iff, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; omega
    rw [heq, Finset.card_empty]

/-- Coordinates of `fVec (fullSkeleton p m)`. -/
lemma fVec_fullSkeleton_apply_natCast (p m j : ℕ) :
    fVec (fullSkeleton p m) (j : ℤ) = if j ≤ m then (p.choose j : ℤ) else 0 := by
  rw [fVec_apply_natCast, faceCount_fullSkeleton]
  split_ifs <;> rfl

/-! ### The Sets $\mathcal{F}_n^{(p)}$, $\mathcal{F}_n$, $S_n^{(p)}$, and $S_n$ -/

private lemma finite_lowerSet_finset (p : ℕ) : Finite (LowerSet (Finset (Fin p))) :=
  Finite.of_injective (fun Δ : LowerSet (Finset (Fin p)) ↦ (Δ : Set (Finset (Fin p))))
    SetLike.coe_injective

/-- The finite set $\mathcal{F}_p$ of all $f$-vectors of order ideals of $\mathcal{P}([p])$. -/
noncomputable def FSet (p : ℕ) : Finset (ℤ →₀ ℤ) :=
  have := finite_lowerSet_finset p
  (Set.finite_range (fVec (p := p))).toFinset

@[simp]
lemma mem_FSet_iff {p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ FSet p ↔ ∃ Δ : LowerSet (Finset (Fin p)), fVec Δ = s := by
  have := finite_lowerSet_finset p
  simp [FSet]

/-- The truncated set of $f$-vectors on at most `p` vertices vanishing in degrees `> m`
(for `m : ℤ`, used in Linusson's count $F^p(m)$ including $m = -1$). -/
noncomputable def FSetGenInt (m : ℤ) (p : ℕ) : Finset (ℤ →₀ ℤ) := by
  classical exact (FSet p).filter (fun s ↦ ∀ j : ℤ, m < j → s j = 0)

@[simp]
lemma mem_FSetGenInt_iff {m : ℤ} {p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ FSetGenInt m p ↔ s ∈ FSet p ∧ ∀ j : ℤ, m < j → s j = 0 := by
  classical simp [FSetGenInt]

/-- The two-parameter set $\mathcal{F}_n^{(p)}$ of $f$-vectors on at most `p` vertices with no
faces of cardinality `> n`. -/
noncomputable def FSetGen (n p : ℕ) : Finset (ℤ →₀ ℤ) :=
  FSetGenInt (n : ℤ) p

/-- Definitional formula for `FSetGen`. -/
lemma FSetGen_def (n p : ℕ) : FSetGen n p = FSetGenInt (n : ℤ) p := by rfl

@[simp]
lemma mem_FSetGen_iff {n p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ FSetGen n p ↔ s ∈ FSet p ∧ ∀ j : ℤ, (n : ℤ) < j → s j = 0 := by
  rw [FSetGen_def, mem_FSetGenInt_iff]

/-- At `p = n`, $\mathcal{F}_n^{(n)}$ coincides with $\mathcal{F}_n$. -/
@[simp]
lemma FSetGen_self (n : ℕ) : FSetGen n n = FSet n := by
  ext s
  simp only [mem_FSetGen_iff, and_iff_left_iff_imp]
  rintro hs j hj
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  exact fVec_apply_of_gt Δ hj

/-- Whenever `p ≤ n`, $\mathcal{F}_n^{(p)} = \mathcal{F}_p$. -/
lemma FSetGen_eq_FSet_of_le {n p : ℕ} (h : p ≤ n) : FSetGen n p = FSet p := by
  ext s
  simp only [mem_FSetGen_iff, and_iff_left_iff_imp]
  rintro hs j hj
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  exact fVec_apply_of_gt Δ (lt_of_le_of_lt (Int.ofNat_le.mpr h) hj)

/-- At `m = -1`, `FSetGenInt (-1) p` consists solely of the zero vector. -/
@[simp]
lemma FSetGenInt_neg_one (p : ℕ) : FSetGenInt (-1) p = {0} := by
  ext s
  simp only [mem_FSetGenInt_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, h0⟩
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
    ext j
    by_cases hj : 0 ≤ j
    · exact h0 j (by omega)
    · exact fVec_apply_of_neg Δ (by omega)
  · rintro rfl
    refine ⟨mem_FSet_iff.mpr ⟨⊥, fVec_bot p⟩, fun j _ ↦ rfl⟩

/-- Monotonicity of `FSetGenInt` in the degree bound `m`. -/
lemma FSetGenInt_mono_left {m₁ m₂ : ℤ} {p : ℕ} (h : m₁ ≤ m₂) :
    FSetGenInt m₁ p ⊆ FSetGenInt m₂ p := fun _ hs ↦ by
  rw [mem_FSetGenInt_iff] at hs ⊢
  exact ⟨hs.1, fun j hj ↦ hs.2 j (lt_of_le_of_lt h hj)⟩

/-- Monotonicity of `FSet` in the vertex bound `p`. -/
lemma FSet_mono {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) : FSet p₁ ⊆ FSet p₂ := by
  intro s hs
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  rw [mem_FSet_iff]
  let emb : Fin p₁ ↪ Fin p₂ := Fin.castLEEmb h
  let Δ' : LowerSet (Finset (Fin p₂)) :=
    ⟨{τ | ∃ σ ∈ Δ, σ.map emb = τ}, by
      rintro _ τ₂ hle ⟨σ, hσ, rfl⟩
      refine ⟨σ.filter (fun x ↦ emb x ∈ τ₂), Δ.lower (Finset.filter_subset _ _) hσ, ?_⟩
      ext y
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hle hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩⟩
  refine ⟨Δ', ?_⟩
  ext j
  rw [fVec_apply, fVec_apply]
  split_ifs with h0
  · congr 1
    rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
    refine (Finset.card_bij (fun σ _ ↦ σ.map emb) ?_ ?_ ?_).symm
    · intro σ hσ
      rw [LowerSet.mem_facesOfCard] at hσ ⊢
      exact ⟨⟨σ, hσ.1, rfl⟩, by rw [Finset.card_map, hσ.2]⟩
    · intro σ₁ _ σ₂ _ heq
      exact Finset.map_injective emb heq
    · intro τ hτ
      rw [LowerSet.mem_facesOfCard] at hτ
      obtain ⟨⟨σ, hσ, rfl⟩, hcard⟩ := hτ
      exact ⟨σ, LowerSet.mem_facesOfCard.mpr ⟨hσ, by simpa using hcard⟩, rfl⟩
  · rfl

/-- An $f$-vector in `FSet q` with `s 1 ≤ p` already belongs to `FSet p`: every order ideal
with at most `p` singleton faces embeds into `Fin p` preserving face counts. -/
lemma mem_FSet_of_mem_FSet_of_one_le {p q : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet q)
    (h1 : s 1 ≤ (p : ℤ)) : s ∈ FSet p := by
  classical
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  let verts : Finset (Fin q) := Finset.univ.filter (fun v ↦ ({v} : Finset (Fin q)) ∈ Δ)
  have hverts_card : verts.card ≤ p := by
    have hbij : verts.card = Δ.faceCount 1 := by
      rw [LowerSet.faceCount_def]
      refine Finset.card_bij (fun v _ ↦ ({v} : Finset (Fin q))) ?_ ?_ ?_
      · intro v hv
        rw [LowerSet.mem_facesOfCard]
        exact ⟨(Finset.mem_filter.mp hv).2, Finset.card_singleton v⟩
      · intro v₁ _ v₂ _ h; exact Finset.singleton_injective h
      · intro σ hσ
        rw [LowerSet.mem_facesOfCard] at hσ
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hσ.2
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσ.1⟩, rfl⟩
    have h1' : (Δ.faceCount 1 : ℤ) ≤ (p : ℤ) := by
      have hcast : fVec Δ 1 = (Δ.faceCount 1 : ℤ) := fVec_apply_natCast Δ 1
      omega
    omega
  let e : verts ≃ Fin verts.card := Fintype.equivFinOfCardEq (Fintype.card_coe verts)
  let emb : verts ↪ Fin p := e.toEmbedding.trans (Fin.castLEEmb hverts_card)
  have hsub : ∀ σ ∈ Δ, σ ⊆ verts := fun σ hσ v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, Δ.lower (Finset.singleton_subset_iff.mpr hv) hσ⟩
  let mapFace : ∀ σ : Finset (Fin q), σ ⊆ verts → Finset (Fin p) :=
    fun σ hσ ↦ (σ.attach.map ⟨fun x : σ ↦ (⟨x.1, hσ x.2⟩ : verts), fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : verts → Fin q) h)⟩).map emb
  have hmap_card : ∀ σ (hσ : σ ⊆ verts), (mapFace σ hσ).card = σ.card := fun σ hσ ↦ by
    simp [mapFace]
  let Δ' : LowerSet (Finset (Fin p)) :=
    ⟨{τ | ∃ σ, ∃ hσ : σ ∈ Δ, mapFace σ (hsub σ hσ) = τ}, by
      rintro _ τ₂ hle ⟨σ, hσ, rfl⟩
      let σ₁ : Finset (Fin q) := σ.filter (fun v ↦
        ∃ hv : v ∈ verts, emb ⟨v, hv⟩ ∈ τ₂)
      have hσ₁_sub : σ₁ ⊆ σ := Finset.filter_subset _ _
      have hσ₁ : σ₁ ∈ Δ := Δ.lower hσ₁_sub hσ
      refine ⟨σ₁, hσ₁, ?_⟩
      ext y
      constructor
      · intro hy
        simp only [mapFace, Finset.mem_map, Finset.mem_attach, true_and] at hy
        obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
        obtain ⟨_, hmem⟩ := (Finset.mem_filter.mp x.2).2
        exact hmem
      · intro hy
        have hy2 := hle hy
        simp only [mapFace, Finset.mem_map, Finset.mem_attach, true_and] at hy2 ⊢
        obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy2
        have hx1 : x.1 ∈ σ₁ := Finset.mem_filter.mpr ⟨x.2, hsub σ hσ x.2, hy⟩
        exact ⟨⟨x.1, hsub σ₁ hσ₁ hx1⟩, ⟨⟨x.1, hx1⟩, rfl⟩, rfl⟩⟩
  rw [mem_FSet_iff]
  refine ⟨Δ', ?_⟩
  ext j
  rw [fVec_apply, fVec_apply]
  split_ifs with h0
  · congr 1
    rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
    refine (Finset.card_bij
      (fun σ hσ ↦ mapFace σ (hsub σ (LowerSet.mem_facesOfCard.mp hσ).1)) ?_ ?_ ?_).symm
    · intro σ hσ
      rw [LowerSet.mem_facesOfCard] at hσ ⊢
      exact ⟨⟨σ, hσ.1, rfl⟩, by rw [hmap_card, hσ.2]⟩
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      ext v
      have hv_iff : ∀ σ (hσ : σ ⊆ verts),
          v ∈ σ ↔ ∃ hv : v ∈ verts, emb ⟨v, hv⟩ ∈ mapFace σ hσ := fun σ hσ ↦ by
        constructor
        · intro hv
          refine ⟨hσ hv, ?_⟩
          simp only [mapFace, Finset.mem_map, Finset.mem_attach, true_and]
          exact ⟨⟨v, hσ hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
        · rintro ⟨hv, hmem⟩
          simp only [mapFace, Finset.mem_map, Finset.mem_attach, true_and] at hmem
          obtain ⟨_, ⟨x, rfl⟩, hinj⟩ := hmem
          have hx : x.1 = v := congrArg (Subtype.val : verts → Fin q) (emb.injective hinj)
          exact hx ▸ x.2
      rw [hv_iff σ₁ (hsub σ₁ (LowerSet.mem_facesOfCard.mp hσ₁).1),
        hv_iff σ₂ (hsub σ₂ (LowerSet.mem_facesOfCard.mp hσ₂).1), heq]
    · intro τ hτ
      rw [LowerSet.mem_facesOfCard] at hτ
      obtain ⟨⟨σ, hσ, rfl⟩, hcard⟩ := hτ
      refine ⟨σ, LowerSet.mem_facesOfCard.mpr ⟨hσ, ?_⟩, rfl⟩
      rwa [hmap_card] at hcard
  · rfl

/-- Coordinate characterization of `FSetGen n p` (Linusson's convention): an $f$-vector lies in
$\mathcal{F}_n^{(p)}$ iff it is the $f$-vector of an order ideal on some `Fin q` with
$f_1 \le p$ and $f_j = 0$ for all $j > n$. -/
lemma mem_FSetGen_iff_exists_faceCount_one_le {n p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ FSetGen n p ↔
      (∃ q : ℕ, s ∈ FSet q) ∧ s 1 ≤ (p : ℤ) ∧ ∀ j : ℤ, (n : ℤ) < j → s j = 0 := by
  constructor
  · intro hs
    rw [mem_FSetGen_iff] at hs
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs.1
    refine ⟨⟨p, mem_FSet_iff.mpr ⟨Δ, rfl⟩⟩, ?_, hs.2⟩
    simpa [Nat.choose_one_right] using fVec_le_choose Δ 1
  · rintro ⟨⟨q, hq⟩, h1, hgt⟩
    exact mem_FSetGen_iff.mpr ⟨mem_FSet_of_mem_FSet_of_one_le hq h1, hgt⟩

/-- The set $S_n^{(p)}$ of proper $f$-vectors in $\mathcal{F}_n^{(p)}$, those satisfying
$s(0) = 1$ and $s(1) = p$. -/
noncomputable def SProperGen (n p : ℕ) : Finset (ℤ →₀ ℤ) :=
  (FSetGen n p).filter (fun s ↦ s 0 = 1 ∧ s 1 = (p : ℤ))

/-- Definitional formula for `SProperGen`. -/
lemma SProperGen_def (n p : ℕ) :
    SProperGen n p = (FSetGen n p).filter (fun s ↦ s 0 = 1 ∧ s 1 = (p : ℤ)) := by rfl

@[simp]
lemma mem_SProperGen_iff {n p : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ SProperGen n p ↔ s ∈ FSetGen n p ∧ s 0 = 1 ∧ s 1 = (p : ℤ) := by
  rw [SProperGen_def, Finset.mem_filter]

/-- The set $S_n = S_n^{(n)}$ of proper $f$-vectors on $n$ vertices. -/
noncomputable def SProper (n : ℕ) : Finset (ℤ →₀ ℤ) :=
  SProperGen n n

/-- Definitional formula for `SProper`. -/
lemma SProper_def (n : ℕ) : SProper n = SProperGen n n := by rfl

@[simp]
lemma mem_SProper_iff {n : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ SProper n ↔ s ∈ FSet n ∧ s 0 = 1 ∧ s 1 = (n : ℤ) := by
  rw [SProper_def, mem_SProperGen_iff, FSetGen_self]

/-- Every element of `SProperGen n p` lies in `FSetGen n p`. -/
lemma SProperGen_subset_FSetGen (n p : ℕ) : SProperGen n p ⊆ FSetGen n p :=
  Finset.filter_subset _ _

/-! ### Degree Shifts and Sumsets -/

/-- The degree-shift automorphism `shift d : (ℤ →₀ ℤ) ≃+ (ℤ →₀ ℤ)` defined by
`shift d s j = s (j - d)`. -/
noncomputable def shift (d : ℤ) : (ℤ →₀ ℤ) ≃+ (ℤ →₀ ℤ) :=
  Finsupp.domCongr (Equiv.addRight d)

/-- Evaluation of `shift d s` at coordinate `j`. -/
@[simp]
lemma shift_apply (d : ℤ) (s : ℤ →₀ ℤ) (j : ℤ) : shift d s j = s (j - d) := by
  simp [shift, sub_eq_add_neg]

@[simp]
lemma shift_zero (s : ℤ →₀ ℤ) : shift 0 s = s := by
  ext j; simp

lemma shift_add_apply (d₁ d₂ : ℤ) (s : ℤ →₀ ℤ) :
    shift (d₁ + d₂) s = shift d₁ (shift d₂ s) := by
  ext j; simp [sub_sub]

/-- The summation map $\Sigma_{\boldsymbol{d}}(\boldsymbol{s}_1, \dots, \boldsymbol{s}_r) =
\sum_i \mathrm{shift}^{d_i}(\boldsymbol{s}_i)$. -/
noncomputable def sumsetMap {r : ℕ} (d : Fin r → ℤ) (t : Fin r → (ℤ →₀ ℤ)) : ℤ →₀ ℤ :=
  ∑ i : Fin r, shift (d i) (t i)

/-- Definitional formula for `sumsetMap`. -/
lemma sumsetMap_def {r : ℕ} (d : Fin r → ℤ) (t : Fin r → (ℤ →₀ ℤ)) :
    sumsetMap d t = ∑ i : Fin r, shift (d i) (t i) := by rfl

@[simp]
lemma sumsetMap_apply {r : ℕ} (d : Fin r → ℤ) (t : Fin r → (ℤ →₀ ℤ)) (j : ℤ) :
    sumsetMap d t j = ∑ i : Fin r, t i (j - d i) := by
  rw [sumsetMap_def]
  have hsum : ∀ (S : Finset (Fin r)),
      (∑ i ∈ S, shift (d i) (t i)) j = ∑ i ∈ S, t i (j - d i) := by
    intro S
    classical
    refine Finset.induction_on S (by simp) ?_
    intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, shift_apply, ih]
  exact hsum Finset.univ

/-- The two-parameter sumset $\mathrm{FF}^{(p)}(n; \boldsymbol{d})$. -/
noncomputable def FFSetGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (ℤ →₀ ℤ) :=
  (Fintype.piFinset (fun _ : Fin r ↦ FSetGen n p)).image (sumsetMap d)

/-- Definitional formula for `FFSetGen`. -/
lemma FFSetGen_def (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    FFSetGen n p d =
      (Fintype.piFinset (fun _ : Fin r ↦ FSetGen n p)).image (sumsetMap d) := by rfl

@[simp]
lemma mem_FFSetGen_iff {n p r : ℕ} {d : Fin r → ℤ} {x : ℤ →₀ ℤ} :
    x ∈ FFSetGen n p d ↔
      ∃ t : Fin r → (ℤ →₀ ℤ), (∀ i, t i ∈ FSetGen n p) ∧ sumsetMap d t = x := by
  simp [FFSetGen_def]

/-- The untruncated sumset $\mathrm{FF}(n; \boldsymbol{d}) = \mathrm{FF}^{(n)}(n; \boldsymbol{d})$.
-/
noncomputable def FFSet (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (ℤ →₀ ℤ) :=
  FFSetGen n n d

/-- Definitional formula for `FFSet`. -/
lemma FFSet_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : FFSet n d = FFSetGen n n d := by rfl

@[simp]
lemma mem_FFSet_iff {n r : ℕ} {d : Fin r → ℤ} {x : ℤ →₀ ℤ} :
    x ∈ FFSet n d ↔
      ∃ t : Fin r → (ℤ →₀ ℤ), (∀ i, t i ∈ FSet n) ∧ sumsetMap d t = x := by
  simp [FFSet_def]

/-- The two-parameter proper sumset $\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})$. -/
noncomputable def FFProperGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (ℤ →₀ ℤ) :=
  (Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p)).image (sumsetMap d)

/-- Definitional formula for `FFProperGen`. -/
lemma FFProperGen_def (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    FFProperGen n p d =
      (Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p)).image (sumsetMap d) := by rfl

@[simp]
lemma mem_FFProperGen_iff {n p r : ℕ} {d : Fin r → ℤ} {x : ℤ →₀ ℤ} :
    x ∈ FFProperGen n p d ↔
      ∃ t : Fin r → (ℤ →₀ ℤ), (∀ i, t i ∈ SProperGen n p) ∧ sumsetMap d t = x := by
  simp [FFProperGen_def]

/-- The proper sumset $\mathrm{FF}_{\mathrm{pr}}(n; \boldsymbol{d})$. -/
noncomputable def FFProper (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (ℤ →₀ ℤ) :=
  FFProperGen n n d

/-- Definitional formula for `FFProper`. -/
lemma FFProper_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : FFProper n d = FFProperGen n n d := by rfl

@[simp]
lemma mem_FFProper_iff {n r : ℕ} {d : Fin r → ℤ} {x : ℤ →₀ ℤ} :
    x ∈ FFProper n d ↔
      ∃ t : Fin r → (ℤ →₀ ℤ), (∀ i, t i ∈ SProper n) ∧ sumsetMap d t = x := by
  simp [FFProper_def, SProper_def]

/-! ### The Two Statistics `indegStat` and `topStat` -/

/-- The initial-degree statistic
$\mathrm{indeg}_p(\boldsymbol{s}) = \min\{j : s(j) < \binom{p}{j}\}$,
taking the value $p + 1$ when $s(j) \ge \binom{p}{j}$ for all $0 \le j \le p$. -/
noncomputable def indegStat (p : ℕ) (s : ℤ →₀ ℤ) : ℕ :=
  if h : ∃ j ∈ Finset.range (p + 1), s (j : ℤ) < (p.choose j : ℤ) then
    ((Finset.range (p + 1)).filter (fun j : ℕ ↦ s (j : ℤ) < (p.choose j : ℤ))).min'
      (let ⟨j, hj1, hj2⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩)
  else
    p + 1

/-- Always `indegStat p s ≤ p + 1`. -/
lemma indegStat_le (p : ℕ) (s : ℤ →₀ ℤ) : indegStat p s ≤ p + 1 := by
  rw [indegStat]
  split_ifs with h
  · have hmem := Finset.min'_mem ((Finset.range (p + 1)).filter
      (fun j : ℕ ↦ s (j : ℤ) < (p.choose j : ℤ)))
      (let ⟨j, hj1, hj2⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩)
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · exact le_rfl

/-- Characterization of `indegStat p s = p + 1`. -/
lemma indegStat_eq_succ_iff {p : ℕ} {s : ℤ →₀ ℤ} :
    indegStat p s = p + 1 ↔ ∀ j ≤ p, (p.choose j : ℤ) ≤ s (j : ℤ) := by
  rw [indegStat]
  split_ifs with h
  · constructor
    · intro heq
      have hmem := Finset.min'_mem ((Finset.range (p + 1)).filter
        (fun j : ℕ ↦ s (j : ℤ) < (p.choose j : ℤ)))
        (let ⟨j, hj1, hj2⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩)
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      omega
    · intro hall
      obtain ⟨j, hj1, hj2⟩ := h
      exact absurd (hall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1))) (not_le.mpr hj2)
  · simp only [true_iff]
    intro j hj
    by_contra hlt
    exact h ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), lt_of_not_ge hlt⟩

/-- For `k ≤ p`, `k < indegStat p s` iff `s(i) ≥ p.choose i` for all `i ≤ k`. -/
lemma lt_indegStat_iff {p k : ℕ} {s : ℤ →₀ ℤ} (hk : k ≤ p) :
    k < indegStat p s ↔ ∀ i ≤ k, (p.choose i : ℤ) ≤ s (i : ℤ) := by
  rw [indegStat]
  split_ifs with h
  · set S : Finset ℕ :=
      (Finset.range (p + 1)).filter (fun j : ℕ ↦ s (j : ℤ) < (p.choose j : ℤ))
    have hne : S.Nonempty := let ⟨j, hj1, hj2⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
    constructor
    · intro hlt i hi
      change k < S.min' hne at hlt
      by_contra hbad
      have hmem : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), lt_of_not_ge hbad⟩
      have hle := Finset.min'_le S i hmem
      omega
    · intro hall
      change k < S.min' hne
      have hmem := Finset.min'_mem S hne
      have hlt_min : s (S.min' hne : ℤ) < (p.choose (S.min' hne) : ℤ) :=
        (Finset.mem_filter.mp hmem).2
      by_contra hle
      exact (not_le.mpr hlt_min) (hall (S.min' hne) (Nat.le_of_not_lt hle))
  · constructor
    · intro _ i hi
      by_contra hbad
      exact h ⟨i, Finset.mem_range.mpr (by omega), lt_of_not_ge hbad⟩
    · intro _; omega

/-- Characterization of `indegStat p s = k` for `k ≤ p`. -/
lemma indegStat_eq_iff {p k : ℕ} {s : ℤ →₀ ℤ} (hk : k ≤ p) :
    indegStat p s = k ↔
      (∀ i < k, (p.choose i : ℤ) ≤ s (i : ℤ)) ∧ s (k : ℤ) < (p.choose k : ℤ) := by
  constructor
  · intro heq
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · exact (lt_indegStat_iff (by omega)).mp (by omega) i le_rfl
    · by_contra hge
      have hlt : k < indegStat p s := (lt_indegStat_iff hk).mpr fun i hi ↦ by
        rcases eq_or_lt_of_le hi with rfl | hlt'
        · exact not_lt.mp hge
        · exact (lt_indegStat_iff (by omega)).mp (by omega) i le_rfl
      omega
  · rintro ⟨hall, hlt⟩
    have hle : indegStat p s ≤ k := by
      by_contra hgt
      have hge := (lt_indegStat_iff hk).mp (Nat.lt_of_not_ge hgt) k le_rfl
      omega
    have hge : k ≤ indegStat p s := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Nat.zero_le _
      · have hlt' : k - 1 < indegStat p s :=
          (lt_indegStat_iff (by omega)).mpr fun i hi ↦ hall i (by omega)
        omega
    omega

/-- For `k : ℕ`, `k ≤ indegStat p s` iff `s(i) ≥ p.choose i` for all `i < k` (when `k ≤ p + 1`). -/
lemma le_indegStat_iff {p k : ℕ} {s : ℤ →₀ ℤ} (hk : k ≤ p + 1) :
    k ≤ indegStat p s ↔ ∀ i < k, (p.choose i : ℤ) ≤ s (i : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hk' : k - 1 ≤ p := by omega
    have hiff := lt_indegStat_iff (s := s) hk'
    constructor
    · intro h i hi
      exact hiff.mp (by omega) i (by omega)
    · intro hall
      have hlt := hiff.mpr fun i hi ↦ hall i (by omega)
      omega

@[simp]
lemma indegStat_zero (p : ℕ) : indegStat p 0 = 0 := by
  rw [indegStat_eq_iff (Nat.zero_le p)]
  simp

@[simp]
lemma indegStat_fVec_top (p : ℕ) :
    indegStat p (fVec (⊤ : LowerSet (Finset (Fin p)))) = p + 1 := by
  rw [indegStat_eq_succ_iff]
  intro j _
  simp

/-- For `m ≤ p`, `indegStat p (fVec (fullSkeleton p m)) = m + 1`. -/
lemma indegStat_fVec_fullSkeleton {p m : ℕ} (hm : m ≤ p) :
    indegStat p (fVec (fullSkeleton p m)) = m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [indegStat_eq_succ_iff]
    intro j hj
    rw [fVec_fullSkeleton_apply_natCast]
    simp [hj]
  · rw [indegStat_eq_iff (Nat.succ_le_of_lt hlt)]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [fVec_fullSkeleton_apply_natCast]
      have him : i ≤ m := by omega
      simp [him]
    · rw [fVec_fullSkeleton_apply_natCast]
      have hnot : ¬(m + 1 ≤ m) := by omega
      simp only [hnot, ↓reduceIte]
      exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hlt)

/-- For `1 ≤ p`, properness in $\mathcal{F}_n^{(p)}$ is equivalent to
$\mathrm{indeg}_p(\boldsymbol{s}) \ge 2$. -/
lemma mem_SProperGen_iff_two_le_indeg {n p : ℕ} (hp : 1 ≤ p) {s : ℤ →₀ ℤ} :
    s ∈ SProperGen n p ↔ s ∈ FSetGen n p ∧ 2 ≤ indegStat p s := by
  rw [mem_SProperGen_iff, le_indegStat_iff (by omega)]
  constructor
  · rintro ⟨hs, h0, h1⟩
    refine ⟨hs, fun i hi ↦ ?_⟩
    interval_cases i
    · simpa using h0.ge
    · simpa [Nat.choose_one_right] using h1.ge
  · rintro ⟨hs, hall⟩
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hs).1
    have h0le : s 0 ≤ 1 := by
      rw [← hΔ]; simpa using fVec_le_choose Δ 0
    have h1le : s 1 ≤ (p : ℤ) := by
      rw [← hΔ]; simpa [Nat.choose_one_right] using fVec_le_choose Δ 1
    have h0ge : 1 ≤ s 0 := by simpa using hall 0 (by omega)
    have h1ge : (p : ℤ) ≤ s 1 := by simpa [Nat.choose_one_right] using hall 1 (by omega)
    exact ⟨hs, le_antisymm h0le h0ge, le_antisymm h1le h1ge⟩

/-- The top nonvanishing-degree statistic
$\mathrm{top}(\boldsymbol{s}) = \max\{j \ge 0 : s(j) > 0\}$,
taking the value `-1` when no nonnegative coordinate is positive. -/
noncomputable def topStat (s : ℤ →₀ ℤ) : ℤ :=
  if h : (s.support.filter (fun j ↦ 0 ≤ j ∧ 0 < s j)).Nonempty then
    (s.support.filter (fun j ↦ 0 ≤ j ∧ 0 < s j)).max' h
  else
    -1

/-- Always `-1 ≤ topStat s`. -/
lemma neg_one_le_topStat (s : ℤ →₀ ℤ) : -1 ≤ topStat s := by
  rw [topStat]
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    have h0 := (Finset.mem_filter.mp hmem).2.1
    omega
  · exact le_rfl

/-- Characterization of `topStat s = -1`. -/
lemma topStat_eq_neg_one_iff {s : ℤ →₀ ℤ} :
    topStat s = -1 ↔ ∀ j : ℤ, 0 ≤ j → s j ≤ 0 := by
  rw [topStat]
  split_ifs with h
  · constructor
    · intro heq
      have hmem := Finset.max'_mem _ h
      have h0 := (Finset.mem_filter.mp hmem).2.1
      omega
    · intro hall
      obtain ⟨j, hj⟩ := h
      have hj' := (Finset.mem_filter.mp hj).2
      exact absurd (hall j hj'.1) (not_le.mpr hj'.2)
  · simp only [true_iff]
    intro j hj
    by_contra hpos
    have hlt : 0 < s j := lt_of_not_ge hpos
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (ne_of_gt hlt), hj, hlt⟩⟩

/-- For `-1 ≤ m`, `topStat s ≤ m` iff `s j ≤ 0` for all `j > m` with `j ≥ 0`. -/
lemma topStat_le_iff {s : ℤ →₀ ℤ} {m : ℤ} (hm : -1 ≤ m) :
    topStat s ≤ m ↔ ∀ j : ℤ, m < j → 0 ≤ j → s j ≤ 0 := by
  rw [topStat]
  split_ifs with h
  · constructor
    · intro hle j hjm hj0
      by_contra hpos
      have hlt : 0 < s j := lt_of_not_ge hpos
      have hmem : j ∈ s.support.filter (fun j ↦ 0 ≤ j ∧ 0 < s j) :=
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (ne_of_gt hlt), hj0, hlt⟩
      have hle' := Finset.le_max' _ j hmem
      omega
    · intro hall
      apply Finset.max'_le
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      by_contra hgt
      exact (not_le.mpr hj'.2) (hall j (lt_of_not_ge hgt) hj'.1)
  · constructor
    · intro _ j _ hj0
      by_contra hpos
      have hlt : 0 < s j := lt_of_not_ge hpos
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (ne_of_gt hlt), hj0, hlt⟩⟩
    · intro _; exact hm

/-- For `0 ≤ k`, `topStat s = k` iff `0 < s k` and `s j ≤ 0` for all `j > k`. -/
lemma topStat_eq_iff {s : ℤ →₀ ℤ} {k : ℤ} (hk : 0 ≤ k) :
    topStat s = k ↔ 0 < s k ∧ ∀ j : ℤ, k < j → s j ≤ 0 := by
  constructor
  · intro heq
    have hle : ∀ j : ℤ, k < j → s j ≤ 0 := fun j hjk ↦
      (topStat_le_iff (by omega)).mp heq.le j hjk (by omega)
    have hpos : 0 < s k := by
      by_contra hnk
      have hle' : topStat s ≤ k - 1 :=
        (topStat_le_iff (by omega)).mpr fun j hjm _ ↦ by
          rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | hlt
          · exact not_lt.mp hnk
          · exact hle j hlt
      omega
    exact ⟨hpos, hle⟩
  · rintro ⟨hpos, hall⟩
    have hle : topStat s ≤ k := (topStat_le_iff (by omega)).mpr fun j hjk _ ↦ hall j hjk
    have hge : k ≤ topStat s := by
      by_contra hlt
      have hle' : topStat s ≤ k - 1 := by omega
      have := (topStat_le_iff (by omega)).mp hle' k (by omega) hk
      omega
    exact le_antisymm hle hge

@[simp]
lemma topStat_zero : topStat 0 = -1 := by
  rw [topStat_eq_neg_one_iff]
  intro j _; simp

/-- On `s ∈ FSet p`, `topStat s = -1` iff `s = 0`. -/
lemma topStat_eq_neg_one_iff_eq_zero {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    topStat s = -1 ↔ s = 0 := by
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  rw [topStat_eq_neg_one_iff]
  constructor
  · intro h
    ext j
    by_cases hj : 0 ≤ j
    · exact le_antisymm (h j hj) (fVec_nonneg Δ j)
    · exact fVec_apply_of_neg Δ (by omega)
  · rintro heq j _; simp [heq]

/-- On `s ∈ FSet p`, `topStat s ≤ m` (for `-1 ≤ m`) iff `s j = 0` for all `j > m`. -/
lemma topStat_le_iff_of_mem_FSet {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) {m : ℤ} (hm : -1 ≤ m) :
    topStat s ≤ m ↔ ∀ j : ℤ, m < j → s j = 0 := by
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  rw [topStat_le_iff hm]
  constructor
  · intro hall j hjm
    by_cases hj0 : 0 ≤ j
    · exact le_antisymm (hall j hjm hj0) (fVec_nonneg Δ j)
    · exact fVec_apply_of_neg Δ (by omega)
  · intro hall j hjm _; exact (hall j hjm).le

/-- Every `s ∈ FSetGen n p` satisfies `topStat s ≤ n`. -/
lemma topStat_le_of_mem_FSetGen {n p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSetGen n p) :
    topStat s ≤ (n : ℤ) := by
  rw [mem_FSetGen_iff] at hs
  exact (topStat_le_iff_of_mem_FSet hs.1 (by omega)).mpr hs.2

/-- Every `s ∈ FSet p` satisfies `topStat s ≤ p`. -/
lemma topStat_le_of_mem_FSet {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    topStat s ≤ (p : ℤ) := by
  rw [← FSetGen_self] at hs
  exact topStat_le_of_mem_FSetGen hs

/-- For `m ≤ p`, `topStat (fVec (fullSkeleton p m)) = m`. -/
lemma topStat_fVec_fullSkeleton {p m : ℕ} (hm : m ≤ p) :
    topStat (fVec (fullSkeleton p m)) = (m : ℤ) := by
  rw [topStat_eq_iff (Nat.cast_nonneg m)]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [fVec_fullSkeleton_apply_natCast]
    simp only [le_refl, ↓reduceIte]
    exact_mod_cast Nat.choose_pos hm
  · have hj0 : 0 ≤ j := by omega
    have hgt : ¬(j.toNat ≤ m) := by omega
    have heq : fVec (fullSkeleton p m) j = 0 := by
      rw [← Int.toNat_of_nonneg hj0, fVec_fullSkeleton_apply_natCast]
      simp [hgt]
    exact heq.le

/-- The fundamental inequality
$\mathrm{indeg}_p(\boldsymbol{s}) \le \mathrm{top}(\boldsymbol{s}) + 1$ (`eq:indeg-le-top`)
for every $\boldsymbol{s} \in \mathcal{F}_p$. -/
theorem indegStat_le_topStat_add_one {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    (indegStat p s : ℤ) ≤ topStat s + 1 := by
  by_cases htop : topStat s < (p : ℤ)
  · have hneg := neg_one_le_topStat s
    set k : ℕ := (topStat s + 1).toNat
    have hk_eq : (k : ℤ) = topStat s + 1 := Int.toNat_of_nonneg (by omega)
    have hkp : k ≤ p := by omega
    have hsk : s (k : ℤ) = 0 :=
      (topStat_le_iff_of_mem_FSet hs hneg).mp le_rfl (k : ℤ) (by omega)
    have hlt : s (k : ℤ) < (p.choose k : ℤ) := by
      rw [hsk]; exact_mod_cast Nat.choose_pos hkp
    have hle : indegStat p s ≤ k := by
      by_contra hgt
      have hge := (lt_indegStat_iff hkp).mp (Nat.lt_of_not_ge hgt) k le_rfl
      omega
    omega
  · have hle := indegStat_le p s
    omega

/-- For `s ∈ FSetGen n p`, `indegStat p s ≤ n + 1`. -/
lemma indegStat_le_of_mem_FSetGen {n p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSetGen n p) :
    indegStat p s ≤ n + 1 := by
  have h1 := indegStat_le_topStat_add_one (mem_FSetGen_iff.mp hs).1
  have h2 := topStat_le_of_mem_FSetGen hs
  omega

/-- For `s ∈ FSet p`, `s` is zero iff `indegStat p s = 0`. -/
lemma indegStat_eq_zero_iff_eq_zero {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) :
    indegStat p s = 0 ↔ s = 0 := by
  constructor
  · intro h0
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
    have hlt : fVec Δ 0 < 1 := by
      simpa using ((indegStat_eq_iff (Nat.zero_le p)).mp h0).2
    have hcast : fVec Δ 0 = (Δ.faceCount 0 : ℤ) := fVec_apply_natCast Δ 0
    have hΔ0 : Δ.faceCount 0 = 0 := by omega
    have hbot : Δ = ⊥ := LowerSet.faceCount_zero_eq_zero_iff.mp hΔ0
    simp [hbot]
  · rintro rfl; exact indegStat_zero p

/-! ### The Binomial Box $\mathcal{B}_n$ and Alexander Duality $D_n$ -/

/-- Predicate expressing membership in the binomial box $\mathcal{B}_n$ (`eq:binomial-box`):
supported on $\{0, \dots, n\}$ with $0 \le s(j) \le \binom{n}{j}$ for all $0 \le j \le n$. -/
def IsInBinomialBox (n : ℕ) (s : ℤ →₀ ℤ) : Prop :=
  (∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → s j = 0) ∧
    ∀ j : ℕ, j ≤ n → 0 ≤ s (j : ℤ) ∧ s (j : ℤ) ≤ (n.choose j : ℤ)

/-- Definitional formula for `IsInBinomialBox`. -/
lemma isInBinomialBox_def (n : ℕ) (s : ℤ →₀ ℤ) :
    IsInBinomialBox n s ↔
      (∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → s j = 0) ∧
        ∀ j : ℕ, j ≤ n → 0 ≤ s (j : ℤ) ∧ s (j : ℤ) ≤ (n.choose j : ℤ) := by rfl

/-- Every $f$-vector in $\mathcal{F}_n$ lies in the binomial box $\mathcal{B}_n$. -/
lemma isInBinomialBox_of_mem_FSet {n : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet n) :
    IsInBinomialBox n s := by
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  refine ⟨fun j hj ↦ ?_, fun j _ ↦ ⟨fVec_nonneg Δ j, fVec_le_choose Δ j⟩⟩
  rcases hj with hneg | hgt
  · exact fVec_apply_of_neg Δ hneg
  · exact fVec_apply_of_gt Δ hgt

/-- Nonnegativity of all coordinates of a vector in the binomial box. -/
lemma nonneg_of_isInBinomialBox {n : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox n s) (j : ℤ) :
    0 ≤ s j := by
  by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
  · have h1 := hs.2 j.toNat (by omega)
    simpa [Int.toNat_of_nonneg hj.1] using h1.1
  · rw [hs.1 j (by omega)]

/-- On the binomial box, `s (j : ℤ) ≤ (n.choose j : ℤ)` holds for every `j : ℕ`. -/
lemma le_choose_of_isInBinomialBox {n : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox n s) (j : ℕ) :
    s (j : ℤ) ≤ (n.choose j : ℤ) := by
  by_cases hj : j ≤ n
  · exact (hs.2 j hj).2
  · rw [hs.1 (j : ℤ) (Or.inr (by omega))]
    exact Nat.cast_nonneg _

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  have hsub : ((Finset.univ : Finset (Fin n)).powersetCard k) ⊆
      (Finset.univ : Finset (Fin n)).powerset :=
    fun _ hs ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_powersetCard, Finset.card_powerset] using hcard

private lemma finite_binomialBox (n : ℕ) : {s : ℤ →₀ ℤ | IsInBinomialBox n s}.Finite := by
  let f : {s : ℤ →₀ ℤ // IsInBinomialBox n s} → (Fin (n + 1) → Fin (2 ^ n + 1)) :=
    fun ⟨s, hs⟩ i ↦ ⟨(s (i.val : ℤ)).toNat, by
      have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      have h1 := hs.2 i.val hi
      have h2 := choose_le_two_pow n i.val
      omega⟩
  have hfin : Finite {s : ℤ →₀ ℤ // IsInBinomialBox n s} :=
    Finite.of_injective f fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq ↦ by
      apply Subtype.ext
      ext j
      by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
      · have hval := congrArg (fun g ↦ (g ⟨j.toNat, by omega⟩).val) heq
        simp only [f] at hval
        have hnn₁ := nonneg_of_isInBinomialBox hs₁ j
        have hnn₂ := nonneg_of_isInBinomialBox hs₂ j
        have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.1
        rw [hj'] at hval
        rw [← Int.toNat_of_nonneg hnn₁, ← Int.toNat_of_nonneg hnn₂, hval]
      · rw [hs₁.1 j (by omega), hs₂.1 j (by omega)]
  exact Set.toFinite _

/-- The binomial box $\mathcal{B}_n$ as a finite set (`eq:binomial-box`). -/
noncomputable def binomialBox (n : ℕ) : Finset (ℤ →₀ ℤ) :=
  (finite_binomialBox n).toFinset

@[simp]
lemma mem_binomialBox_iff {n : ℕ} {s : ℤ →₀ ℤ} :
    s ∈ binomialBox n ↔ IsInBinomialBox n s := by
  simp [binomialBox]

/-- `FSet n ⊆ binomialBox n`. -/
lemma FSet_subset_binomialBox (n : ℕ) : FSet n ⊆ binomialBox n :=
  fun _ hs ↦ mem_binomialBox_iff.mpr (isInBinomialBox_of_mem_FSet hs)

/-- The Alexander dual $\Delta^\vee = \{\sigma \subseteq [n] : [n] \setminus \sigma \notin \Delta\}$
of an order ideal $\Delta$ of $\mathcal{P}([n])$ (`eq:def-alexander-dual`). -/
def dualOrderIdeal {n : ℕ} (Δ : LowerSet (Finset (Fin n))) : LowerSet (Finset (Fin n)) :=
  ⟨{σ : Finset (Fin n) | σᶜ ∉ Δ},
    fun _ _ hle hσ hmem ↦ hσ (Δ.lower (Finset.compl_subset_compl.mpr hle) hmem)⟩

@[simp]
lemma mem_dualOrderIdeal_iff {n : ℕ} {Δ : LowerSet (Finset (Fin n))} {σ : Finset (Fin n)} :
    σ ∈ dualOrderIdeal Δ ↔ σᶜ ∉ Δ := by rfl

/-- The Alexander duality map $D_n$ on $\mathbb{Z}^{(\mathbb{Z})}$, defined by
$D_n(\boldsymbol{s})(j) = \binom{n}{j} - s(n - j)$ for $0 \le j \le n$ and $0$ otherwise
(`eq:def-D`). -/
noncomputable def dualBoxMap (n : ℕ) (s : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.onFinset
    ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ))
    (fun j ↦ if 0 ≤ j ∧ j ≤ (n : ℤ) then (n.choose j.toNat : ℤ) - s ((n : ℤ) - j) else 0)
    (fun j hj ↦ by
      simp only [Finset.mem_image, Finset.mem_range]
      split_ifs at hj with h
      · exact ⟨j.toNat, by omega, Int.toNat_of_nonneg h.1⟩
      · exact absurd rfl hj)

/-- Evaluation formula for `dualBoxMap`. -/
lemma dualBoxMap_apply (n : ℕ) (s : ℤ →₀ ℤ) (j : ℤ) :
    dualBoxMap n s j =
      if 0 ≤ j ∧ j ≤ (n : ℤ) then (n.choose j.toNat : ℤ) - s ((n : ℤ) - j) else 0 := by rfl

lemma dualBoxMap_apply_natCast {n j : ℕ} (hj : j ≤ n) (s : ℤ →₀ ℤ) :
    dualBoxMap n s (j : ℤ) = (n.choose j : ℤ) - s ((n - j : ℕ) : ℤ) := by
  rw [dualBoxMap_apply]
  have h : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) := ⟨Nat.cast_nonneg j, Int.ofNat_le.mpr hj⟩
  simp [h, Int.ofNat_sub hj]

lemma dualBoxMap_apply_of_outside (n : ℕ) (s : ℤ →₀ ℤ) {j : ℤ}
    (hj : j < 0 ∨ (n : ℤ) < j) : dualBoxMap n s j = 0 := by
  rw [dualBoxMap_apply]
  have h : ¬(0 ≤ j ∧ j ≤ (n : ℤ)) := by omega
  simp [h]

/-! ### Linusson's Counts and the Joint Distribution $A_n^{(p)}$ -/

/-- Linusson's count $F^p(m)$ of $f$-vectors on at most $p$ vertices with no face of size $> m$
(with $F^p(m) = 0$ for $m \le -2$, matching `def-linusson` and `rem-fnn2-sharp`). -/
noncomputable def linussonF (p : ℕ) (m : ℤ) : ℕ :=
  if -1 ≤ m then (FSetGenInt m p).card else 0

/-- Definitional formula for `linussonF`. -/
lemma linussonF_def (p : ℕ) (m : ℤ) :
    linussonF p m = if -1 ≤ m then (FSetGenInt m p).card else 0 := by rfl

lemma linussonF_of_ge_neg_one (p : ℕ) {m : ℤ} (hm : -1 ≤ m) :
    linussonF p m = (FSetGenInt m p).card := by
  rw [linussonF_def]
  simp [hm]

lemma linussonF_of_lt_neg_one (p : ℕ) {m : ℤ} (hm : m < -1) :
    linussonF p m = 0 := by
  rw [linussonF_def]
  have h : ¬(-1 ≤ m) := by omega
  simp [h]

@[simp]
lemma linussonF_natCast (p n : ℕ) : linussonF p (n : ℤ) = (FSetGen n p).card := by
  rw [linussonF_of_ge_neg_one p (by omega), FSetGen_def]

/-- At `p = n`, Linusson's count $F^n(n)$ equals $|\mathcal{F}_n|$. -/
lemma linussonF_self (n : ℕ) : linussonF n (n : ℤ) = (FSet n).card := by
  rw [linussonF_natCast, FSetGen_self]

/-- Linusson's refined count $E^p(m, k)$ of $f$-vectors on at most $p$ vertices with no face of
size $> m$ and $\mathrm{indeg}_p = k + 1$ (with convention $E^p(m, k) = 0$ for $m \le -2$ or
$k \le -2$, matching `def-linusson` and `eq:E-minus-two`). -/
noncomputable def linussonE (p : ℕ) (m k : ℤ) : ℕ :=
  if -1 ≤ m ∧ -1 ≤ k then
    ((FSetGenInt m p).filter (fun s ↦ (indegStat p s : ℤ) = k + 1)).card
  else 0

/-- Definitional formula for `linussonE`. -/
lemma linussonE_def (p : ℕ) (m k : ℤ) :
    linussonE p m k =
      if -1 ≤ m ∧ -1 ≤ k then
        ((FSetGenInt m p).filter (fun s ↦ (indegStat p s : ℤ) = k + 1)).card
      else 0 := by rfl

lemma linussonE_of_ge (p : ℕ) {m k : ℤ} (hm : -1 ≤ m) (hk : -1 ≤ k) :
    linussonE p m k = ((FSetGenInt m p).filter (fun s ↦ (indegStat p s : ℤ) = k + 1)).card := by
  rw [linussonE_def]
  simp [hm, hk]

lemma linussonE_of_lt_neg_one_left (p : ℕ) {m : ℤ} (hm : m < -1) (k : ℤ) :
    linussonE p m k = 0 := by
  rw [linussonE_def]
  have h : ¬(-1 ≤ m ∧ -1 ≤ k) := by omega
  simp [h]

@[simp]
lemma linussonE_neg_two (p : ℕ) (k : ℤ) : linussonE p (-2) k = 0 :=
  linussonE_of_lt_neg_one_left p (by omega) k

/-- The joint distribution $A_n^{(p)}[\tau][\rho] =
\#\{\boldsymbol{s} \in \mathcal{F}_n^{(p)} : \mathrm{top}(\boldsymbol{s}) = \tau,\
\mathrm{indeg}_p(\boldsymbol{s}) = \rho\}$ (`def-A`, `eq:Ap`). -/
noncomputable def jointDistGen (n p : ℕ) (τ ρ : ℤ) : ℕ :=
  ((FSetGen n p).filter (fun s ↦ topStat s = τ ∧ (indegStat p s : ℤ) = ρ)).card

/-- Definitional formula for `jointDistGen`. -/
lemma jointDistGen_def (n p : ℕ) (τ ρ : ℤ) :
    jointDistGen n p τ ρ =
      ((FSetGen n p).filter (fun s ↦ topStat s = τ ∧ (indegStat p s : ℤ) = ρ)).card := by rfl

/-- The untruncated joint distribution $A_n[\tau][\rho] = A_n^{(n)}[\tau][\rho]$ (`def-A`). -/
noncomputable def jointDist (n : ℕ) (τ ρ : ℤ) : ℕ :=
  jointDistGen n n τ ρ

/-- Definitional formula for `jointDist`. -/
lemma jointDist_def (n : ℕ) (τ ρ : ℤ) : jointDist n τ ρ = jointDistGen n n τ ρ := by rfl

/-- `jointDistGen n p τ ρ` vanishes outside `-1 ≤ τ ≤ n`, `0 ≤ ρ ≤ n + 1`, and `ρ ≤ τ + 1`. -/
lemma jointDistGen_eq_zero_of_not_support {n p : ℕ} {τ ρ : ℤ}
    (h : ¬(-1 ≤ τ ∧ τ ≤ (n : ℤ) ∧ 0 ≤ ρ ∧ ρ ≤ τ + 1)) :
    jointDistGen n p τ ρ = 0 := by
  rw [jointDistGen_def, Finset.card_eq_zero]
  ext s
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  rintro hs hτ hρ
  apply h
  refine ⟨hτ ▸ neg_one_le_topStat s, hτ ▸ topStat_le_of_mem_FSetGen hs,
    hρ ▸ Nat.cast_nonneg _, ?_⟩
  have hle := indegStat_le_topStat_add_one (mem_FSetGen_iff.mp hs).1
  omega

/-! ### Chained Tuples $\mathrm{CT}^{(p)}$ and $\mathrm{CT}_{\mathrm{pr}}^{(p)}$ -/

/-- The chaining condition (`def-chained`, `eq:chaining-absolute`) on a tuple
$t : \mathrm{Fin}\,r \to \mathbb{Z}^{(\mathbb{Z})}$ over $p$ vertices with shift vector $d$:
for every consecutive pair $(i, i + 1)$, $\mathrm{top}(t_i) + d_i < \mathrm{indeg}_p(t_{i+1}) +
d_{i+1}$ (equivalently $\mathrm{top}(t_i) < \mathrm{indeg}_p(t_{i+1}) + (d_{i+1} - d_i)$). -/
def IsChainedGen (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (t : Fin r → (ℤ →₀ ℤ)) : Prop :=
  ∀ (i : Fin r) (h : i.val + 1 < r),
    topStat (t i) + d i < (indegStat p (t ⟨i.val + 1, h⟩) : ℤ) + d ⟨i.val + 1, h⟩

/-- Definitional formula for `IsChainedGen`. -/
lemma isChainedGen_def (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (t : Fin r → (ℤ →₀ ℤ)) :
    IsChainedGen p d t ↔
      ∀ (i : Fin r) (h : i.val + 1 < r),
        topStat (t i) + d i < (indegStat p (t ⟨i.val + 1, h⟩) : ℤ) + d ⟨i.val + 1, h⟩ := by rfl

/-- Gap form of `IsChainedGen` (`eq:chaining-condition`). -/
lemma isChainedGen_iff_gap {p r : ℕ} {d : Fin r → ℤ} {t : Fin r → (ℤ →₀ ℤ)} :
    IsChainedGen p d t ↔
      ∀ (i : Fin r) (h : i.val + 1 < r),
        topStat (t i) <
          (indegStat p (t ⟨i.val + 1, h⟩) : ℤ) + (d ⟨i.val + 1, h⟩ - d i) := by
  simp only [isChainedGen_def]
  constructor <;> intro h i hi <;> have := h i hi <;> omega

/-- The finite set $\mathrm{CT}^{(p)}(n; \boldsymbol{d})$ of chained tuples in
$(\mathcal{F}_n^{(p)})^r$. -/
noncomputable def CTSetGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Finset (Fin r → (ℤ →₀ ℤ)) :=
  by classical exact (Fintype.piFinset (fun _ : Fin r ↦ FSetGen n p)).filter (IsChainedGen p d)

@[simp]
lemma mem_CTSetGen_iff {n p r : ℕ} {d : Fin r → ℤ} {t : Fin r → (ℤ →₀ ℤ)} :
    t ∈ CTSetGen n p d ↔ (∀ i, t i ∈ FSetGen n p) ∧ IsChainedGen p d t := by
  classical simp [CTSetGen]

/-- The finite set $\mathrm{CT}(n; \boldsymbol{d}) = \mathrm{CT}^{(n)}(n; \boldsymbol{d})$
(`eq:chained-set`). -/
noncomputable def CTSet (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (Fin r → (ℤ →₀ ℤ)) :=
  CTSetGen n n d

/-- Definitional formula for `CTSet`. -/
lemma CTSet_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : CTSet n d = CTSetGen n n d := by rfl

@[simp]
lemma mem_CTSet_iff {n r : ℕ} {d : Fin r → ℤ} {t : Fin r → (ℤ →₀ ℤ)} :
    t ∈ CTSet n d ↔ (∀ i, t i ∈ FSet n) ∧ IsChainedGen n d t := by
  simp [CTSet_def]

/-- The finite set $\mathrm{CT}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})$ of proper-chained tuples in
$(S_n^{(p)})^r$. -/
noncomputable def CTProperGen (n p : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Finset (Fin r → (ℤ →₀ ℤ)) :=
  by classical exact (Fintype.piFinset (fun _ : Fin r ↦ SProperGen n p)).filter (IsChainedGen p d)

@[simp]
lemma mem_CTProperGen_iff {n p r : ℕ} {d : Fin r → ℤ} {t : Fin r → (ℤ →₀ ℤ)} :
    t ∈ CTProperGen n p d ↔ (∀ i, t i ∈ SProperGen n p) ∧ IsChainedGen p d t := by
  classical simp [CTProperGen]

/-- The finite set $\mathrm{CT}_{\mathrm{pr}}(n; \boldsymbol{d})$ of proper-chained tuples in
$S_n^r$. -/
noncomputable def CTProper (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Finset (Fin r → (ℤ →₀ ℤ)) :=
  CTProperGen n n d

/-- Definitional formula for `CTProper`. -/
lemma CTProper_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : CTProper n d = CTProperGen n n d := by rfl

@[simp]
lemma mem_CTProper_iff {n r : ℕ} {d : Fin r → ℤ} {t : Fin r → (ℤ →₀ ℤ)} :
    t ∈ CTProper n d ↔ (∀ i, t i ∈ SProper n) ∧ IsChainedGen n d t := by
  simp [CTProper_def, SProper_def]

end Papers.arxiv_2610_14985
