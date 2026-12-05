module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2608_17130.RetractionDefs

/-!
# Weak-Map Posets, Galois Connections, and Rank-Function Retraction

This module formalizes Sections 4.1 and 4.2 of Ari Pomeranz, *Caged Retractions of Polymatroids*
(`arXiv:2608.17130`): the weak-map orders on M-convex sets and discrete polymatroid rank
functions, the order isomorphism between them, the Galois connections $\iota_\kappa \dashv
\mathrm{Ret}_\kappa$ and $\jmath_\kappa \dashv \mathrm{Ret}_\kappa$, the rank-function formula
for $\kappa$-retraction, the identification of both retractions via Galois-connection uniqueness,
and the varying-ground-set functoriality and adjunction for constant cages.

## Main declarations

- `WeakMapMConvex`, `WeakMapRank`, `MConv`, `CagedMConv`, `iotaCaged`, `PMat`, `CagedPMat`,
  `jmathCaged`: weak-map orders, poset carriers, and caged-subposet inclusions.
- `equivalence_of_posets`, `weakMapRank_rankOfMConvex_iff`, `mConvOrderIsoPMat`,
  `cagedMConvOrderIsoCagedPMat`: four-way equivalence of weak-map conditions and poset
  isomorphisms `MConv n ≃o PMat n` and `CagedMConv κ ≃o CagedPMat κ`.
- `retractCaged`, `retract_galoisConnection`, `isGreatest_retractCaged`: the Galois connection
  $\iota_\kappa \dashv \mathrm{Ret}_\kappa$ on M-convex sets.
- `rankRetract`, `isPolymatroidRank_rankRetract`, `isCagedRank_rankRetract`, `rankRetractCaged`,
  `rankRetract_galoisConnection`, `isGreatest_rankRetractCaged`: rank-function $\kappa$-retraction
  and the Galois connection $\jmath_\kappa \dashv \mathrm{Ret}_\kappa$.
- `rankOfMConvex_retract`, `mConvexOfRank_rankRetract`: agreement of the M-convex and
  rank-function retractions under the cryptomorphism.
- `constCage`, `WeakMapOn`, `isPolymatroidRank_pushforward`, `WeakMapOn.rankRetract_constCage`,
  `weakMapOn_rankRetract_constCage_iff`, `constCage_reindex_comm`,
  `rankRetract_constCage_equiv`: constant-cage functoriality, varying-ground-set adjunction, and
  relabeling equivariance.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{def:weak_map_order_mconvex}`: `WeakMapMConvex`, `MConv`, `CagedMConv`, `iotaCaged`.
- `\label{def:weak_map_order_rank}`: `WeakMapRank`, `PMat`, `CagedPMat`, `jmathCaged`.
- `\label{prop:equivalence_of_posets}`: `equivalence_of_posets`, `weakMapRank_rankOfMConvex_iff`.
- `\label{corr:equivalence_of_posets}`: `mConvOrderIsoPMat`, `cagedMConvOrderIsoCagedPMat`.
- `\label{thm:reflection_as_M_convex}`: `retractCaged`, `retract_galoisConnection`,
  `isGreatest_retractCaged`, `isGreatest_retract_one`, `exists_matroid_of_caged_one`.
- `\label{def:rank_function_retraction}`: `rankRetract`, `rankRetract_def`, `rankRetract_eq_sInf`,
  `rankRetract_singleton`.
- `\label{thm:rank_retraction_is_polymatroid}`: `isPolymatroidRank_rankRetract`,
  `isCagedRank_rankRetract`.
- `\label{thm:rank_retraction_galois}`: `rankRetractCaged`, `rankRetract_galoisConnection`,
  `isGreatest_rankRetractCaged`.
- `\label{cor:both_reflections_same}`: `rankOfMConvex_retract`, `mConvexOfRank_rankRetract`.
- `\label{remark:categorical_retraction}`: `constCage`, `WeakMapOn`,
  `isPolymatroidRank_pushforward`, `WeakMapOn.rankRetract_constCage`,
  `weakMapOn_rankRetract_constCage_iff`, `WeakMapOn.rankRetractCaged_constCage`,
  `weakMapOn_rankRetractCaged_constCage_iff`, `constCage_reindex_comm`,
  `rankRetract_constCage_equiv`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

/-! ### 1. Weak-Map Posets and Order Isomorphism -/

section WeakMapPosets

/-- Weak-map relation from `J₁` to `J₂` on M-convex sets ($J_2 \preceq J_1$): every $\alpha \in J_2$
is dominated coordinatewise by some $\beta \in J_1$. -/
def WeakMapMConvex {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) : Prop :=
  ∀ α ∈ J₂, ∃ β ∈ J₁, α ≤ β

lemma weakMapMConvex_def {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) :
    WeakMapMConvex J₁ J₂ ↔ ∀ α ∈ J₂, ∃ β ∈ J₁, α ≤ β := Iff.rfl

lemma weakMapMConvex_refl {n : ℕ} (J : Set (Fin n → ℕ)) : WeakMapMConvex J J :=
  fun α hα ↦ ⟨α, hα, le_rfl⟩

lemma weakMapMConvex_trans {n : ℕ} {J₁ J₂ J₃ : Set (Fin n → ℕ)}
    (h12 : WeakMapMConvex J₁ J₂) (h23 : WeakMapMConvex J₂ J₃) : WeakMapMConvex J₁ J₃ :=
  fun α hα ↦
    let ⟨β, hβ, hαβ⟩ := h23 α hα
    let ⟨γ, hγ, hβγ⟩ := h12 β hβ
    ⟨γ, hγ, hαβ.trans hβγ⟩

/-- Weak-map relation from `f₁` to `f₂` on polymatroid rank functions ($f_2 \preceq f_1$):
$f_2(A) \le f_1(A)$ for every subset $A \subseteq [n]$. -/
def WeakMapRank {n : ℕ} (f₁ f₂ : Finset (Fin n) → ℕ) : Prop :=
  ∀ A : Finset (Fin n), f₂ A ≤ f₁ A

lemma weakMapRank_def {n : ℕ} (f₁ f₂ : Finset (Fin n) → ℕ) :
    WeakMapRank f₁ f₂ ↔ ∀ A : Finset (Fin n), f₂ A ≤ f₁ A := Iff.rfl

lemma weakMapRank_refl {n : ℕ} (f : Finset (Fin n) → ℕ) : WeakMapRank f f :=
  fun _ ↦ le_rfl

lemma weakMapRank_trans {n : ℕ} {f₁ f₂ f₃ : Finset (Fin n) → ℕ}
    (h12 : WeakMapRank f₁ f₂) (h23 : WeakMapRank f₂ f₃) : WeakMapRank f₁ f₃ :=
  fun A ↦ (h23 A).trans (h12 A)

/-- The poset $\mathbf{MConv}$ of M-convex sets on `Fin n` ordered by the weak-map order
($J_2 \le J_1 \iff \mathrm{WeakMapMConvex}\, J_1\, J_2$). -/
@[ext] structure MConv (n : ℕ) : Type where
  /-- Underlying M-convex set of coordinate vectors. -/
  val : Set (Fin n → ℕ)
  /-- Witness that `val` is an M-convex set. -/
  property : IsMConvexSet val

/-- Weak-map partial order on `MConv n`. -/
instance (n : ℕ) : PartialOrder (MConv n) where
  le J₂ J₁ := WeakMapMConvex J₁.1 J₂.1
  le_refl J := weakMapMConvex_refl J.1
  le_trans _ _ _ h32 h21 := weakMapMConvex_trans h21 h32
  le_antisymm J₂ J₁ h21 h12 := by
    have hsub : ∀ {A B : MConv n}, WeakMapMConvex B.1 A.1 → WeakMapMConvex A.1 B.1 →
        A.1 ⊆ B.1 := by
      intro A B hAB hBA α hα
      obtain ⟨β, hβ, hαβ⟩ := hAB α hα
      obtain ⟨γ, hγ, hβγ⟩ := hBA β hβ
      have hsize : vecSize α = vecSize γ := A.2.vecSize_eq hα hγ
      have heq : α = β := by
        by_contra hne
        have hlt : α < β := lt_of_le_of_ne hαβ hne
        have h1 : vecSize α < vecSize β := vecSize_lt_of_lt hlt
        have h2 : vecSize β ≤ vecSize γ := vecSize_mono hβγ
        omega
      exact heq ▸ hβ
    exact MConv.ext (Subset.antisymm (hsub h21 h12) (hsub h12 h21))

lemma MConv.le_iff {n : ℕ} {J₁ J₂ : MConv n} : J₂ ≤ J₁ ↔ WeakMapMConvex J₁.1 J₂.1 := Iff.rfl

/-- Induced subposet $\mathbf{MConv}_\kappa$ of $\kappa$-caged M-convex sets on `Fin n`. -/
@[ext] structure CagedMConv {n : ℕ} (κ : Fin n → ℕ) : Type where
  /-- Underlying M-convex set in `MConv n`. -/
  val : MConv n
  /-- Witness that `val` is $\kappa$-caged. -/
  property : IsCaged κ val.1

/-- Induced weak-map partial order on `CagedMConv κ`. -/
instance {n : ℕ} (κ : Fin n → ℕ) : PartialOrder (CagedMConv κ) :=
  PartialOrder.lift CagedMConv.val (fun _ _ h ↦ CagedMConv.ext h)

lemma CagedMConv.le_iff {n : ℕ} {κ : Fin n → ℕ} {K₁ K₂ : CagedMConv κ} :
    K₁ ≤ K₂ ↔ K₁.1 ≤ K₂.1 := Iff.rfl

/-- Inclusion order homomorphism $\iota_\kappa \colon \mathbf{MConv}_\kappa \hookrightarrow
\mathbf{MConv}$. -/
def iotaCaged {n : ℕ} (κ : Fin n → ℕ) : CagedMConv κ →o MConv n where
  toFun K := K.1
  monotone' _ _ h := h

@[simp] lemma iotaCaged_apply {n : ℕ} (κ : Fin n → ℕ) (K : CagedMConv κ) :
    iotaCaged κ K = K.1 := by rfl

lemma iotaCaged_le_iff {n : ℕ} {κ : Fin n → ℕ} {K₁ K₂ : CagedMConv κ} :
    iotaCaged κ K₁ ≤ iotaCaged κ K₂ ↔ K₁ ≤ K₂ := Iff.rfl

/-- The poset $\mathbf{PMat}$ of discrete polymatroid rank functions on `Fin n` ordered by
the weak-map order ($f_2 \le f_1 \iff \mathrm{WeakMapRank}\, f_1\, f_2$). -/
@[ext] structure PMat (n : ℕ) : Type where
  /-- Underlying polymatroid rank function. -/
  val : Finset (Fin n) → ℕ
  /-- Witness that `val` is a polymatroid rank function. -/
  property : IsPolymatroidRank val

/-- Weak-map partial order on `PMat n`. -/
instance (n : ℕ) : PartialOrder (PMat n) where
  le f₂ f₁ := WeakMapRank f₁.1 f₂.1
  le_refl f := weakMapRank_refl f.1
  le_trans _ _ _ h32 h21 := weakMapRank_trans h21 h32
  le_antisymm _ _ h21 h12 := PMat.ext (funext fun A ↦
    Nat.le_antisymm ((weakMapRank_def _ _).mp h21 A) ((weakMapRank_def _ _).mp h12 A))

lemma PMat.le_iff {n : ℕ} {f₁ f₂ : PMat n} : f₂ ≤ f₁ ↔ WeakMapRank f₁.1 f₂.1 := Iff.rfl

/-- Induced subposet $\mathbf{PMat}_\kappa$ of $\kappa$-caged polymatroid rank functions on
`Fin n`. -/
@[ext] structure CagedPMat {n : ℕ} (κ : Fin n → ℕ) : Type where
  /-- Underlying polymatroid rank function in `PMat n`. -/
  val : PMat n
  /-- Witness that `val` is $\kappa$-caged. -/
  property : IsCagedRank κ val.1

/-- Induced weak-map partial order on `CagedPMat κ`. -/
instance {n : ℕ} (κ : Fin n → ℕ) : PartialOrder (CagedPMat κ) :=
  PartialOrder.lift CagedPMat.val (fun _ _ h ↦ CagedPMat.ext h)

lemma CagedPMat.le_iff {n : ℕ} {κ : Fin n → ℕ} {g₁ g₂ : CagedPMat κ} :
    g₁ ≤ g₂ ↔ g₁.1 ≤ g₂.1 := Iff.rfl

/-- Inclusion order homomorphism $\jmath_\kappa \colon \mathbf{PMat}_\kappa \hookrightarrow
\mathbf{PMat}$. -/
def jmathCaged {n : ℕ} (κ : Fin n → ℕ) : CagedPMat κ →o PMat n where
  toFun g := g.1
  monotone' _ _ h := h

@[simp] lemma jmathCaged_apply {n : ℕ} (κ : Fin n → ℕ) (g : CagedPMat κ) :
    jmathCaged κ g = g.1 := by rfl

lemma jmathCaged_le_iff {n : ℕ} {κ : Fin n → ℕ} {g₁ g₂ : CagedPMat κ} :
    jmathCaged κ g₁ ≤ jmathCaged κ g₂ ↔ g₁ ≤ g₂ := Iff.rfl

private lemma tfae_of_cycle4 {P₁ P₂ P₃ P₄ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h34 : P₃ → P₄) (h41 : P₄ → P₁) :
    List.TFAE [P₁, P₂, P₃, P₄] := by
  have h13 : P₁ → P₃ := fun h ↦ h23 (h12 h)
  have h14 : P₁ → P₄ := fun h ↦ h34 (h13 h)
  have h24 : P₂ → P₄ := fun h ↦ h34 (h23 h)
  have h21 : P₂ → P₁ := fun h ↦ h41 (h24 h)
  have h31 : P₃ → P₁ := fun h ↦ h41 (h34 h)
  have h32 : P₃ → P₂ := fun h ↦ h12 (h31 h)
  have h42 : P₄ → P₂ := fun h ↦ h12 (h41 h)
  have h43 : P₄ → P₃ := fun h ↦ h23 (h42 h)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨h12, h21⟩
  · exact ⟨h13, h31⟩
  · exact ⟨h14, h41⟩
  · exact ⟨h21, h12⟩
  · exact Iff.rfl
  · exact ⟨h23, h32⟩
  · exact ⟨h24, h42⟩
  · exact ⟨h31, h13⟩
  · exact ⟨h32, h23⟩
  · exact Iff.rfl
  · exact ⟨h34, h43⟩
  · exact ⟨h41, h14⟩
  · exact ⟨h42, h24⟩
  · exact ⟨h43, h34⟩
  · exact Iff.rfl

/-- Four-way equivalence of weak-map conditions between two polymatroid rank functions `f₁`, `f₂`
and their associated M-convex sets `mConvexOfRank f₁`, `mConvexOfRank f₂`. -/
theorem equivalence_of_posets {n : ℕ} {f₁ f₂ : Finset (Fin n) → ℕ}
    (hf₁ : IsPolymatroidRank f₁) (hf₂ : IsPolymatroidRank f₂) :
    List.TFAE
      [ WeakMapRank f₁ f₂,
        ∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
          ∃ α ∈ mConvexOfRank f₁, vecSum β A ≤ vecSum α A,
        ∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
          ∃ α ∈ mConvexOfRank f₁, ∀ i ∈ A, β i ≤ α i,
        WeakMapMConvex (mConvexOfRank f₁) (mConvexOfRank f₂) ] := by
  have hJ₁ : IsMConvexSet (mConvexOfRank f₁) := isMConvexSet_mConvexOfRank hf₁
  have hJ₂ : IsMConvexSet (mConvexOfRank f₂) := isMConvexSet_mConvexOfRank hf₂
  have h12 : WeakMapRank f₁ f₂ →
      ∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
        ∃ α ∈ mConvexOfRank f₁, vecSum β A ≤ vecSum α A := by
    intro hle β hβ A
    obtain ⟨α, hα, hαeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ₁ A
    rw [rankOfMConvex_mConvexOfRank hf₁] at hαeq
    exact ⟨α, hα, ((mem_mConvexOfRank_iff.mp hβ).1 A).trans ((hle A).trans hαeq.symm.le)⟩
  have h23 :
      (∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
        ∃ α ∈ mConvexOfRank f₁, vecSum β A ≤ vecSum α A) →
      (∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
        ∃ α ∈ mConvexOfRank f₁, ∀ i ∈ A, β i ≤ α i) := by
    classical
    intro h2 β hβ A
    suffices h : ∀ k : ℕ, ∀ B : Finset (Fin n), B.card = k →
        ∃ α ∈ mConvexOfRank f₁, ∀ i ∈ B, β i ≤ α i from h A.card A rfl
    intro k
    refine Nat.strongRecOn k fun k ih B hk ↦ ?_
    let C : Finset (Fin n → ℕ) :=
      hJ₁.finite.toFinset.filter fun α ↦ vecSum β B ≤ vecSum α B
    have hCne : C.Nonempty := by
      obtain ⟨α₀, hα₀, hle⟩ := h2 β hβ B
      exact ⟨α₀, Finset.mem_filter.mpr ⟨hJ₁.finite.mem_toFinset.mpr hα₀, hle⟩⟩
    let score : (Fin n → ℕ) → ℕ := fun α ↦ ∑ i ∈ B, (β i - α i)
    obtain ⟨α, hαC, hαmin⟩ := C.exists_min_image score hCne
    obtain ⟨hαfin, hsum⟩ := Finset.mem_filter.mp hαC
    have hαJ : α ∈ mConvexOfRank f₁ := hJ₁.finite.mem_toFinset.mp hαfin
    refine ⟨α, hαJ, fun i hi ↦ ?_⟩
    by_contra! hlt_i
    let S_gt : Finset (Fin n) := B.filter fun m ↦ β m < α m
    have hSgt_ne : S_gt.Nonempty := by
      by_contra hSgt_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hSgt_empty
      have hle_all : ∀ m ∈ B, α m ≤ β m := fun m hmB ↦ by
        by_contra! hgt
        have hmmem : m ∈ S_gt := Finset.mem_filter.mpr ⟨hmB, hgt⟩
        rw [hSgt_empty] at hmmem
        exact Finset.notMem_empty m hmmem
      have hsum_lt : vecSum α B < vecSum β B := by
        rw [vecSum_def, vecSum_def]
        exact Finset.sum_lt_sum hle_all ⟨i, hi, hlt_i⟩
      omega
    have hsub_card : (B \ S_gt).card < k := by
      rw [← hk]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) hSgt_ne)
    obtain ⟨α', hα'J, hα'ge⟩ := ih (B \ S_gt).card hsub_card (B \ S_gt) rfl
    have hi_sdiff : i ∈ B \ S_gt :=
      Finset.mem_sdiff.mpr ⟨hi, fun hmem ↦ by
        have hgt := (Finset.mem_filter.mp hmem).2
        omega⟩
    have hα'i : β i ≤ α' i := hα'ge i hi_sdiff
    obtain ⟨j, hjlt, hα1J, _⟩ := hJ₁.exchange hαJ hα'J (hlt_i.trans_le hα'i)
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hα1_sum : vecSum β B ≤ vecSum (elemExch α i j) B := by
      have hstep := vecSum_elemExch (α := α) (i := i) (j := j) (by omega) B
      by_cases hjB : j ∈ B
      · have hjgt : j ∈ S_gt := by
          by_contra hjnot
          have hj_sdiff : j ∈ B \ S_gt := Finset.mem_sdiff.mpr ⟨hjB, hjnot⟩
          have hβj := hα'ge j hj_sdiff
          exact hjnot (Finset.mem_filter.mpr ⟨hjB, by omega⟩)
        split_ifs at hstep; omega
      · split_ifs at hstep; omega
    have hα1C : elemExch α i j ∈ C :=
      Finset.mem_filter.mpr ⟨hJ₁.finite.mem_toFinset.mpr hα1J, hα1_sum⟩
    have hscore_lt : score (elemExch α i j) < score α := by
      refine Finset.sum_lt_sum (fun m hmB ↦ ?_) ⟨i, hi, ?_⟩
      · by_cases hmi : m = i
        · subst hmi; rw [elemExch_apply_left α hij]; omega
        · by_cases hmj : m = j
          · subst hmj
            have hmgt : m ∈ S_gt := by
              by_contra hmnot
              have hm_sdiff : m ∈ B \ S_gt := Finset.mem_sdiff.mpr ⟨hmB, hmnot⟩
              have hβm := hα'ge m hm_sdiff
              exact hmnot (Finset.mem_filter.mpr ⟨hmB, by omega⟩)
            have hβm : β m < α m := (Finset.mem_filter.mp hmgt).2
            rw [elemExch_apply_right α hij]
            omega
          · rw [elemExch_apply_of_ne α hmi hmj]
      · rw [elemExch_apply_left α hij]; omega
    have hmin := hαmin (elemExch α i j) hα1C
    omega
  have h34 :
      (∀ β ∈ mConvexOfRank f₂, ∀ A : Finset (Fin n),
        ∃ α ∈ mConvexOfRank f₁, ∀ i ∈ A, β i ≤ α i) →
      WeakMapMConvex (mConvexOfRank f₁) (mConvexOfRank f₂) := fun h β hβ ↦ by
    obtain ⟨α, hα, hle⟩ := h β hβ Finset.univ
    exact ⟨α, hα, fun i ↦ hle i (Finset.mem_univ i)⟩
  have h41 : WeakMapMConvex (mConvexOfRank f₁) (mConvexOfRank f₂) → WeakMapRank f₁ f₂ := by
    intro h A
    obtain ⟨β, hβ, hβeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ₂ A
    rw [rankOfMConvex_mConvexOfRank hf₂] at hβeq
    obtain ⟨α, hα, hβα⟩ := h β hβ
    calc
      f₂ A = vecSum β A := hβeq.symm
      _ ≤ vecSum α A := vecSum_mono_vec hβα A
      _ ≤ f₁ A := (mem_mConvexOfRank_iff.mp hα).1 A
  exact tfae_of_cycle4 h12 h23 h34 h41

/-- Equivalence of weak-map orders on M-convex sets `J₁`, `J₂` and their rank functions
`rankOfMConvex J₁`, `rankOfMConvex J₂`. -/
theorem weakMapRank_rankOfMConvex_iff {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    WeakMapRank (rankOfMConvex J₁) (rankOfMConvex J₂) ↔ WeakMapMConvex J₁ J₂ := by
  have htfae := equivalence_of_posets
    (isPolymatroidRank_rankOfMConvex hJ₁) (isPolymatroidRank_rankOfMConvex hJ₂)
  have h14 := htfae.out 1 4
  rwa [mConvexOfRank_rankOfMConvex hJ₁, mConvexOfRank_rankOfMConvex hJ₂] at h14

/-- Order isomorphism `MConv n ≃o PMat n` induced by the Herzog–Hibi cryptomorphism. -/
noncomputable def mConvOrderIsoPMat (n : ℕ) : MConv n ≃o PMat n where
  toFun J := ⟨rankOfMConvex J.1, isPolymatroidRank_rankOfMConvex J.2⟩
  invFun f := ⟨mConvexOfRank f.1, isMConvexSet_mConvexOfRank f.2⟩
  left_inv J := MConv.ext (mConvexOfRank_rankOfMConvex J.2)
  right_inv f := PMat.ext (rankOfMConvex_mConvexOfRank f.2)
  map_rel_iff' {J₂ J₁} := by
    rw [PMat.le_iff, MConv.le_iff]
    exact weakMapRank_rankOfMConvex_iff J₁.2 J₂.2

@[simp] lemma mConvOrderIsoPMat_apply {n : ℕ} (J : MConv n) :
    (mConvOrderIsoPMat n J).1 = rankOfMConvex J.1 := by rfl

@[simp] lemma mConvOrderIsoPMat_symm_apply {n : ℕ} (f : PMat n) :
    ((mConvOrderIsoPMat n).symm f).1 = mConvexOfRank f.1 := by rfl

/-- Restricted order isomorphism `CagedMConv κ ≃o CagedPMat κ` between $\kappa$-caged M-convex
sets and $\kappa$-caged polymatroid rank functions. -/
noncomputable def cagedMConvOrderIsoCagedPMat {n : ℕ} (κ : Fin n → ℕ) :
    CagedMConv κ ≃o CagedPMat κ where
  toFun K := ⟨mConvOrderIsoPMat n K.1, by
    rw [mConvOrderIsoPMat_apply,
      ← isCaged_mConvexOfRank_iff (isPolymatroidRank_rankOfMConvex K.1.2),
      mConvexOfRank_rankOfMConvex K.1.2]
    exact K.2⟩
  invFun g := ⟨(mConvOrderIsoPMat n).symm g.1, by
    rw [mConvOrderIsoPMat_symm_apply, isCaged_mConvexOfRank_iff g.1.2]
    exact g.2⟩
  left_inv K := CagedMConv.ext ((mConvOrderIsoPMat n).left_inv K.1)
  right_inv g := CagedPMat.ext ((mConvOrderIsoPMat n).right_inv g.1)
  map_rel_iff' {K₂ K₁} := (mConvOrderIsoPMat n).map_rel_iff

@[simp] lemma cagedMConvOrderIsoCagedPMat_apply {n : ℕ} (κ : Fin n → ℕ) (K : CagedMConv κ) :
    (cagedMConvOrderIsoCagedPMat κ K).1 = mConvOrderIsoPMat n K.1 := by rfl

@[simp] lemma cagedMConvOrderIsoCagedPMat_symm_apply {n : ℕ} (κ : Fin n → ℕ) (g : CagedPMat κ) :
    ((cagedMConvOrderIsoCagedPMat κ).symm g).1 = (mConvOrderIsoPMat n).symm g.1 := by rfl

end WeakMapPosets

/-! ### 2. Galois Connections and Rank-Function Retraction -/

section RetractionGalois

/-- The $\kappa$-retraction viewed as an order-preserving map `MConv n →o CagedMConv κ`. -/
def retractCaged {n : ℕ} (κ : Fin n → ℕ) : MConv n →o CagedMConv κ where
  toFun J := ⟨⟨retract κ J.1, isMConvexSet_retract J.2 κ⟩, isCaged_retract κ J.1⟩
  monotone' J₂ J₁ h x hx := by
    obtain ⟨α, hα, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
    obtain ⟨β, hβ, hαβ⟩ := h α hα
    obtain ⟨y, hy, hky⟩ := exists_retract_ge_kproj J₁.2 κ hβ
    exact ⟨y, hy, (kproj_mono κ hαβ).trans hky⟩

@[simp] lemma retractCaged_apply {n : ℕ} (κ : Fin n → ℕ) (J : MConv n) :
    (retractCaged κ J).1.1 = retract κ J.1 := by rfl

/-- The inclusion $\iota_\kappa$ and $\kappa$-retraction form a Galois connection
$\iota_\kappa \dashv \mathrm{Ret}_\kappa$. -/
theorem retract_galoisConnection {n : ℕ} (κ : Fin n → ℕ) :
    GaloisConnection (iotaCaged κ) (retractCaged κ) := by
  intro K J
  constructor
  · intro h β hβ
    obtain ⟨α, hα, hβα⟩ := h β hβ
    have hβκ : β ≤ κ := (isCaged_def κ K.1.1).mp K.2 β hβ
    have hle_proj : β ≤ kproj κ α := by
      rw [kproj_def]
      exact le_inf hβα hβκ
    obtain ⟨x, hx, hkx⟩ := exists_retract_ge_kproj J.2 κ hα
    exact ⟨x, hx, hle_proj.trans hkx⟩
  · intro h
    have hret_le : iotaCaged κ (retractCaged κ J) ≤ J := fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
      exact ⟨α, hα, kproj_le_left κ α⟩
    exact weakMapMConvex_trans hret_le h

/-- Equivalently, `retractCaged κ J` is the greatest $\kappa$-caged M-convex set below `J`
in the weak-map order. -/
theorem isGreatest_retractCaged {n : ℕ} (κ : Fin n → ℕ) (J : MConv n) :
    IsGreatest {K : CagedMConv κ | iotaCaged κ K ≤ J} (retractCaged κ J) :=
  ⟨(retract_galoisConnection κ).l_u_le J, fun K hK ↦ (retract_galoisConnection κ K J).mp hK⟩

/-- Every `1`-caged M-convex set corresponds to a unique matroid on `Set.univ`. -/
theorem exists_matroid_of_caged_one {n : ℕ} (K : CagedMConv (1 : Fin n → ℕ)) :
    ∃! M : Matroid (Fin n), M.E = Set.univ ∧ matroidToMConvex M = K.1.1 :=
  exists_matroid_of_le_one K.1.2 ((isCaged_def 1 K.1.1).mp K.2)

/-- When $\kappa = \mathbf{1}$, `retractCaged 1 J` is the greatest matroid below `J` in the
weak-map order. -/
theorem isGreatest_retract_one {n : ℕ} (J : MConv n) :
    IsGreatest {K : CagedMConv (1 : Fin n → ℕ) | iotaCaged 1 K ≤ J} (retractCaged 1 J) :=
  isGreatest_retractCaged 1 J

/-- Rank-function $\kappa$-retraction:
$\mathrm{Ret}_\kappa(f)(X) = \min_{Y \subseteq X} (f(Y) + \kappa(X \setminus Y))$. -/
def rankRetract {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) (X : Finset (Fin n)) : ℕ :=
  X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦ f Y + vecSum κ (X \ Y)

lemma rankRetract_def {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) (X : Finset (Fin n)) :
    rankRetract κ f X =
      X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦ f Y + vecSum κ (X \ Y) := by rfl

lemma rankRetract_le {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) {X Y : Finset (Fin n)}
    (hY : Y ⊆ X) : rankRetract κ f X ≤ f Y + vecSum κ (X \ Y) :=
  Finset.inf'_le (fun Z ↦ f Z + vecSum κ (X \ Z)) (Finset.mem_powerset.mpr hY)

lemma le_rankRetract_iff {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ) {X : Finset (Fin n)}
    {m : ℕ} : m ≤ rankRetract κ f X ↔ ∀ Y ⊆ X, m ≤ f Y + vecSum κ (X \ Y) := by
  rw [rankRetract_def, Finset.le_inf'_iff]
  simp [Finset.mem_powerset]

lemma exists_subset_eq_rankRetract {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ)
    (X : Finset (Fin n)) : ∃ Y ⊆ X, rankRetract κ f X = f Y + vecSum κ (X \ Y) := by
  obtain ⟨Y, hY, hEq⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty X)
    (fun Z ↦ f Z + vecSum κ (X \ Z))
  exact ⟨Y, Finset.mem_powerset.mp hY, hEq⟩

lemma rankRetract_le_self {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ)
    (X : Finset (Fin n)) : rankRetract κ f X ≤ f X := by
  simpa using rankRetract_le κ f (Finset.Subset.refl X)

/-- Equivalence between `rankRetract κ f X` and the set infimum over all subsets `Y ⊆ X`. -/
theorem rankRetract_eq_sInf {n : ℕ} (κ : Fin n → ℕ) (f : Finset (Fin n) → ℕ)
    (X : Finset (Fin n)) :
    rankRetract κ f X = sInf ((fun Y ↦ f Y + vecSum κ (X \ Y)) '' {Y | Y ⊆ X}) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨∅, Finset.empty_subset X, rfl⟩⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact rankRetract_le κ f hY
  · obtain ⟨Y, hY, hEq⟩ := exists_subset_eq_rankRetract κ f X
    rw [hEq]
    exact Nat.sInf_le ⟨Y, hY, rfl⟩

/-- Evaluation of `rankRetract κ f` on a singleton `{i}` when `f ∅ = 0`:
$\mathrm{Ret}_\kappa(f)(\{i\}) = \min(f(\{i\}), \kappa_i)$. -/
theorem rankRetract_singleton {n : ℕ} (κ : Fin n → ℕ) {f : Finset (Fin n) → ℕ}
    (h0 : f ∅ = 0) (i : Fin n) : rankRetract κ f {i} = min (f {i}) (κ i) := by
  refine le_antisymm ?_ ((le_rankRetract_iff κ f).mpr fun Y hY ↦ ?_)
  · refine le_min (rankRetract_le_self κ f {i}) ?_
    have h := rankRetract_le κ f (Finset.empty_subset {i})
    simpa [h0] using h
  · rcases Finset.subset_singleton_iff.mp hY with rfl | rfl
    · simp [h0]
    · simp

private lemma vecSum_add_vecSum_sdiff {n : ℕ} (κ : Fin n → ℕ) {Y X : Finset (Fin n)}
    (hY : Y ⊆ X) : vecSum κ Y + vecSum κ (X \ Y) = vecSum κ X := by
  rw [← vecSum_union_disjoint κ Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset hY]

/-- For any polymatroid rank function `f` and cage `κ`, `rankRetract κ f` is a polymatroid rank
function. -/
theorem isPolymatroidRank_rankRetract {n : ℕ} (κ : Fin n → ℕ) {f : Finset (Fin n) → ℕ}
    (hf : IsPolymatroidRank f) : IsPolymatroidRank (rankRetract κ f) := by
  have hf_rk := (isPolymatroidRank_def f).mp hf
  refine (isPolymatroidRank_def (rankRetract κ f)).mpr ⟨?_, fun X₁ X₂ hX ↦ ?_, fun X₁ X₂ ↦ ?_⟩
  · have h := rankRetract_le_self κ f ∅
    rw [hf_rk.1] at h
    exact Nat.eq_zero_of_le_zero h
  · obtain ⟨Y₂, hY₂, hEq⟩ := exists_subset_eq_rankRetract κ f X₂
    let Y₁ : Finset (Fin n) := X₁ ∩ Y₂
    have hY₁ : Y₁ ⊆ X₁ := Finset.inter_subset_left
    have hY₁₂ : Y₁ ⊆ Y₂ := Finset.inter_subset_right
    have hsdiff : X₁ \ Y₁ ⊆ X₂ \ Y₂ := by
      intro i hi
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨hX hi.1, fun hi₂ ↦ hi.2 (Finset.mem_inter.mpr ⟨hi.1, hi₂⟩)⟩
    calc
      rankRetract κ f X₁ ≤ f Y₁ + vecSum κ (X₁ \ Y₁) := rankRetract_le κ f hY₁
      _ ≤ f Y₂ + vecSum κ (X₂ \ Y₂) :=
        add_le_add (hf_rk.2.1 hY₁₂) (vecSum_mono_set κ hsdiff)
      _ = rankRetract κ f X₂ := hEq.symm
  · obtain ⟨Y₁, hY₁, hEq₁⟩ := exists_subset_eq_rankRetract κ f X₁
    obtain ⟨Y₂, hY₂, hEq₂⟩ := exists_subset_eq_rankRetract κ f X₂
    have hYU : Y₁ ∪ Y₂ ⊆ X₁ ∪ X₂ := Finset.union_subset_union hY₁ hY₂
    have hYI : Y₁ ∩ Y₂ ⊆ X₁ ∩ X₂ := Finset.inter_subset_inter hY₁ hY₂
    have hleU := rankRetract_le κ f hYU
    have hleI := rankRetract_le κ f hYI
    have hsubmod := hf_rk.2.2 Y₁ Y₂
    have hmod₁ := vecSum_add_vecSum_sdiff κ hY₁
    have hmod₂ := vecSum_add_vecSum_sdiff κ hY₂
    have hmodU := vecSum_add_vecSum_sdiff κ hYU
    have hmodI := vecSum_add_vecSum_sdiff κ hYI
    have hmodX := vecSum_union_add_inter κ X₁ X₂
    have hmodY := vecSum_union_add_inter κ Y₁ Y₂
    omega

/-- For any polymatroid rank function `f` and cage `κ`, `rankRetract κ f` is $\kappa$-caged. -/
theorem isCagedRank_rankRetract {n : ℕ} (κ : Fin n → ℕ) {f : Finset (Fin n) → ℕ}
    (hf : IsPolymatroidRank f) : IsCagedRank κ (rankRetract κ f) := by
  rw [isCagedRank_iff_singleton (isPolymatroidRank_rankRetract κ hf)]
  intro i
  rw [rankRetract_singleton κ ((isPolymatroidRank_def f).mp hf).1 i]
  exact min_le_right _ _

/-- The rank-function $\kappa$-retraction viewed as an order-preserving map
`PMat n →o CagedPMat κ`. -/
def rankRetractCaged {n : ℕ} (κ : Fin n → ℕ) : PMat n →o CagedPMat κ where
  toFun f := ⟨⟨rankRetract κ f.1, isPolymatroidRank_rankRetract κ f.2⟩,
    isCagedRank_rankRetract κ f.2⟩
  monotone' f₂ f₁ h X := by
    obtain ⟨Y, hY, hEq⟩ := exists_subset_eq_rankRetract κ f₁.1 X
    calc
      rankRetract κ f₂.1 X ≤ f₂.1 Y + vecSum κ (X \ Y) := rankRetract_le κ f₂.1 hY
      _ ≤ f₁.1 Y + vecSum κ (X \ Y) := Nat.add_le_add_right (h Y) _
      _ = rankRetract κ f₁.1 X := hEq.symm

@[simp] lemma rankRetractCaged_apply {n : ℕ} (κ : Fin n → ℕ) (f : PMat n) :
    (rankRetractCaged κ f).1.1 = rankRetract κ f.1 := by rfl

/-- The inclusion $\jmath_\kappa$ and rank-function $\kappa$-retraction form a Galois connection
$\jmath_\kappa \dashv \mathrm{Ret}_\kappa$. -/
theorem rankRetract_galoisConnection {n : ℕ} (κ : Fin n → ℕ) :
    GaloisConnection (jmathCaged κ) (rankRetractCaged κ) := by
  intro g f
  constructor
  · intro h X
    refine (le_rankRetract_iff κ f.1).mpr fun Y hY ↦ ?_
    have hunion : Y ∪ (X \ Y) = X := Finset.union_sdiff_of_subset hY
    have hinter : Y ∩ (X \ Y) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint.symm
    have hg_rk := (isPolymatroidRank_def g.1.1).mp g.1.2
    have hsub := hg_rk.2.2 Y (X \ Y)
    rw [hunion, hinter, hg_rk.1, add_zero] at hsub
    have hcg : g.1.1 (X \ Y) ≤ vecSum κ (X \ Y) := (isCagedRank_def κ g.1.1).mp g.2 (X \ Y)
    have hgf : g.1.1 Y ≤ f.1 Y := h Y
    omega
  · intro h X
    exact (h X).trans (rankRetract_le_self κ f.1 X)

/-- Equivalently, `rankRetractCaged κ f` is the greatest $\kappa$-caged polymatroid rank
function below `f` in the weak-map order. -/
theorem isGreatest_rankRetractCaged {n : ℕ} (κ : Fin n → ℕ) (f : PMat n) :
    IsGreatest {g : CagedPMat κ | jmathCaged κ g ≤ f} (rankRetractCaged κ f) :=
  ⟨(rankRetract_galoisConnection κ).l_u_le f,
    fun g hg ↦ (rankRetract_galoisConnection κ g f).mp hg⟩

/-- The rank function of `retract κ J` equals `rankRetract κ (rankOfMConvex J)`. -/
theorem rankOfMConvex_retract {n : ℕ} (κ : Fin n → ℕ) {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) :
    rankOfMConvex (retract κ J) = rankRetract κ (rankOfMConvex J) := by
  let e := mConvOrderIsoPMat n
  let eK := cagedMConvOrderIsoCagedPMat κ
  have gc_e : GaloisConnection e e.symm := fun _ _ ↦ e.le_symm_apply.symm
  have gc_eK : GaloisConnection eK.symm eK := fun _ _ ↦ eK.symm.le_symm_apply.symm
  have gc_comp : GaloisConnection (e ∘ iotaCaged κ ∘ eK.symm) (eK ∘ retractCaged κ ∘ e.symm) :=
    (gc_eK.compose (retract_galoisConnection κ)).compose gc_e
  have hl : ∀ g : CagedPMat κ, (e ∘ iotaCaged κ ∘ eK.symm) g = jmathCaged κ g := fun g ↦
    PMat.ext (rankOfMConvex_mConvexOfRank g.1.2)
  have hu := gc_comp.u_unique (rankRetract_galoisConnection κ) hl (b := e ⟨J, hJ⟩)
  have hval := congrArg (fun g : CagedPMat κ ↦ g.1.1) hu
  simpa [e, eK] using hval

/-- Dual identification: `mConvexOfRank (rankRetract κ f)` equals `retract κ (mConvexOfRank f)`. -/
theorem mConvexOfRank_rankRetract {n : ℕ} (κ : Fin n → ℕ) {f : Finset (Fin n) → ℕ}
    (hf : IsPolymatroidRank f) :
    mConvexOfRank (rankRetract κ f) = retract κ (mConvexOfRank f) := by
  have hJ : IsMConvexSet (mConvexOfRank f) := isMConvexSet_mConvexOfRank hf
  have h := rankOfMConvex_retract κ hJ
  rw [rankOfMConvex_mConvexOfRank hf] at h
  have h' := congrArg mConvexOfRank h
  rw [mConvexOfRank_rankOfMConvex (isMConvexSet_retract hJ κ)] at h'
  exact h'.symm

end RetractionGalois

/-! ### 3. Constant Cages, Varying Ground Sets, and Relabeling -/

section ConstantCage

/-- Constant cage $m \cdot \mathbf{1}$ on `Fin n`. -/
def constCage {n : ℕ} (m : ℕ) : Fin n → ℕ := fun _ ↦ m

lemma constCage_def {n : ℕ} (m : ℕ) : constCage (n := n) m = fun _ ↦ m := by rfl

@[simp] lemma constCage_apply {n : ℕ} (m : ℕ) (i : Fin n) : constCage m i = m := by rfl

lemma constCage_one {n : ℕ} : constCage (n := n) 1 = 1 := by rfl

private lemma vecSum_constCage {n : ℕ} (m : ℕ) (S : Finset (Fin n)) :
    vecSum (constCage m) S = m * S.card := by
  simp [vecSum_def, constCage_def, mul_comm]

/-- Weak-map relation along a ground-set map $\varphi \colon [n_1] \to [n_2]$:
$f_2(B) \le f_1(\varphi^{-1}(B))$ for every $B \subseteq [n_2]$. -/
def WeakMapOn {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f₁ : Finset (Fin n₁) → ℕ)
    (f₂ : Finset (Fin n₂) → ℕ) : Prop :=
  ∀ B : Finset (Fin n₂), f₂ B ≤ f₁ (Finset.univ.filter fun a ↦ φ a ∈ B)

lemma weakMapOn_def {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f₁ : Finset (Fin n₁) → ℕ)
    (f₂ : Finset (Fin n₂) → ℕ) :
    WeakMapOn φ f₁ f₂ ↔
      ∀ B : Finset (Fin n₂), f₂ B ≤ f₁ (Finset.univ.filter fun a ↦ φ a ∈ B) := Iff.rfl

@[simp] lemma weakMapOn_id_iff {n : ℕ} (f₁ f₂ : Finset (Fin n) → ℕ) :
    WeakMapOn id f₁ f₂ ↔ WeakMapRank f₁ f₂ := by
  simp [weakMapOn_def, weakMapRank_def]

lemma WeakMapOn.comp {n₁ n₂ n₃ : ℕ} {φ : Fin n₁ → Fin n₂} {ψ : Fin n₂ → Fin n₃}
    {f₁ : Finset (Fin n₁) → ℕ} {f₂ : Finset (Fin n₂) → ℕ} {f₃ : Finset (Fin n₃) → ℕ}
    (hφ : WeakMapOn φ f₁ f₂) (hψ : WeakMapOn ψ f₂ f₃) : WeakMapOn (ψ ∘ φ) f₁ f₃ := by
  intro B
  refine (hψ B).trans ((hφ _).trans_eq ?_)
  congr 1; ext a; simp

/-- Pushing forward a polymatroid rank function `f` along any map $\varphi \colon [n_1] \to [n_2]$
via $B \mapsto f(\varphi^{-1}(B))$ yields a polymatroid rank function on `Fin n₂`. -/
theorem isPolymatroidRank_pushforward {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    {f : Finset (Fin n₁) → ℕ} (hf : IsPolymatroidRank f) :
    IsPolymatroidRank fun B : Finset (Fin n₂) ↦ f (Finset.univ.filter fun a ↦ φ a ∈ B) := by
  have hf_rk := (isPolymatroidRank_def f).mp hf
  refine (isPolymatroidRank_def _).mpr ⟨?_, fun B₁ B₂ hB ↦ ?_, fun B₁ B₂ ↦ ?_⟩
  · simpa using hf_rk.1
  · refine hf_rk.2.1 fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, hB ha.2⟩
  · have hU : Finset.univ.filter (fun a ↦ φ a ∈ B₁ ∪ B₂) =
        Finset.univ.filter (fun a ↦ φ a ∈ B₁) ∪ Finset.univ.filter (fun a ↦ φ a ∈ B₂) := by
      ext a; simp [Finset.mem_union]
    have hI : Finset.univ.filter (fun a ↦ φ a ∈ B₁ ∩ B₂) =
        Finset.univ.filter (fun a ↦ φ a ∈ B₁) ∩ Finset.univ.filter (fun a ↦ φ a ∈ B₂) := by
      ext a; simp [Finset.mem_inter]
    rw [hU, hI]
    exact hf_rk.2.2 _ _

private lemma sdiff_card_le_preim_sdiff_card {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (B : Finset (Fin n₂)) (Y₁ : Finset (Fin n₁)) :
    let Y₂ := B.filter fun b ↦ ∀ a : Fin n₁, φ a = b → a ∈ Y₁
    (B \ Y₂).card ≤ ((Finset.univ.filter fun a ↦ φ a ∈ B) \ Y₁).card := by
  classical
  intro Y₂
  have hsub : B \ Y₂ ⊆ ((Finset.univ.filter fun a ↦ φ a ∈ B) \ Y₁).image φ := by
    intro b hb
    obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
    have hnot : ¬ ∀ a : Fin n₁, φ a = b → a ∈ Y₁ := fun h ↦
      hbnot (Finset.mem_filter.mpr ⟨hbB, h⟩)
    push Not at hnot
    obtain ⟨a, haeq, haY⟩ := hnot
    exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, haeq.symm ▸ hbB⟩, haY⟩, haeq⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Functoriality of constant-cage retraction under weak maps with varying ground sets. -/
theorem WeakMapOn.rankRetract_constCage {n₁ n₂ : ℕ} (m : ℕ) {φ : Fin n₁ → Fin n₂}
    {f₁ : Finset (Fin n₁) → ℕ} {f₂ : Finset (Fin n₂) → ℕ}
    (hf₁ : Monotone f₁) (hφ : WeakMapOn φ f₁ f₂) :
    WeakMapOn φ (rankRetract (constCage m) f₁) (rankRetract (constCage m) f₂) := by
  intro B
  refine (le_rankRetract_iff (constCage m) f₁).mpr fun Y₁ _ ↦ ?_
  let Y₂ : Finset (Fin n₂) := B.filter fun b ↦ ∀ a : Fin n₁, φ a = b → a ∈ Y₁
  have hY₂B : Y₂ ⊆ B := Finset.filter_subset _ B
  have hpre_sub : (Finset.univ.filter fun a ↦ φ a ∈ Y₂) ⊆ Y₁ := fun a ha ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2 a rfl
  have hcard := sdiff_card_le_preim_sdiff_card φ B Y₁
  calc
    rankRetract (constCage m) f₂ B ≤ f₂ Y₂ + vecSum (constCage m) (B \ Y₂) :=
      rankRetract_le (constCage m) f₂ hY₂B
    _ ≤ f₁ (Finset.univ.filter fun a ↦ φ a ∈ Y₂) + vecSum (constCage m) (B \ Y₂) :=
      Nat.add_le_add_right (hφ Y₂) _
    _ ≤ f₁ Y₁ + vecSum (constCage m) ((Finset.univ.filter fun a ↦ φ a ∈ B) \ Y₁) := by
      rw [vecSum_constCage, vecSum_constCage]
      exact add_le_add (hf₁ hpre_sub) (Nat.mul_le_mul_left m hcard)

/-- Varying-ground-set adjunction for constant cages: for a monotone `f₁` and an `m`-caged
polymatroid rank function `f₂`, weak maps along `φ` from `rankRetract (constCage m) f₁` to `f₂`
biject with weak maps along `φ` from `f₁` to `f₂`. -/
theorem weakMapOn_rankRetract_constCage_iff {n₁ n₂ : ℕ} (m : ℕ) {φ : Fin n₁ → Fin n₂}
    {f₁ : Finset (Fin n₁) → ℕ} {f₂ : Finset (Fin n₂) → ℕ}
    (hf₁ : Monotone f₁) (hf₂ : IsPolymatroidRank f₂) (hc₂ : IsCagedRank (constCage m) f₂) :
    WeakMapOn φ (rankRetract (constCage m) f₁) f₂ ↔ WeakMapOn φ f₁ f₂ := by
  constructor
  · intro h B
    exact (h B).trans (rankRetract_le_self (constCage m) f₁ _)
  · intro h B
    refine (le_rankRetract_iff (constCage m) f₁).mpr fun Y₁ _ ↦ ?_
    let Y₂ : Finset (Fin n₂) := B.filter fun b ↦ ∀ a : Fin n₁, φ a = b → a ∈ Y₁
    have hY₂B : Y₂ ⊆ B := Finset.filter_subset _ B
    have hunion : Y₂ ∪ (B \ Y₂) = B := Finset.union_sdiff_of_subset hY₂B
    have hinter : Y₂ ∩ (B \ Y₂) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint.symm
    have hf₂_rk := (isPolymatroidRank_def f₂).mp hf₂
    have hsub := hf₂_rk.2.2 Y₂ (B \ Y₂)
    rw [hunion, hinter, hf₂_rk.1, add_zero] at hsub
    have hpre_sub : (Finset.univ.filter fun a ↦ φ a ∈ Y₂) ⊆ Y₁ := fun a ha ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2 a rfl
    have hcard := sdiff_card_le_preim_sdiff_card φ B Y₁
    have hc_bound := (isCagedRank_def (constCage m) f₂).mp hc₂ (B \ Y₂)
    have hf₂_le : f₂ Y₂ ≤ f₁ Y₁ := (h Y₂).trans (hf₁ hpre_sub)
    rw [vecSum_constCage] at hc_bound ⊢
    have hmul : m * (B \ Y₂).card ≤ m * ((Finset.univ.filter fun a ↦ φ a ∈ B) \ Y₁).card :=
      Nat.mul_le_mul_left m hcard
    omega

/-- Bundled `PMat` functoriality of `rankRetractCaged (constCage m)` under `WeakMapOn φ`. -/
theorem WeakMapOn.rankRetractCaged_constCage {n₁ n₂ : ℕ} (m : ℕ) {φ : Fin n₁ → Fin n₂}
    {f₁ : PMat n₁} {f₂ : PMat n₂} (hφ : WeakMapOn φ f₁.1 f₂.1) :
    WeakMapOn φ (rankRetractCaged (constCage m) f₁).1.1
      (rankRetractCaged (constCage m) f₂).1.1 :=
  hφ.rankRetract_constCage m ((isPolymatroidRank_def f₁.1).mp f₁.2).2.1

/-- Bundled `PMat`/`CagedPMat` adjunction for `rankRetractCaged (constCage m)` and
`jmathCaged (constCage m)` with varying ground sets `φ : Fin n₁ → Fin n₂`. -/
theorem weakMapOn_rankRetractCaged_constCage_iff {n₁ n₂ : ℕ} (m : ℕ) {φ : Fin n₁ → Fin n₂}
    (f₁ : PMat n₁) (g : CagedPMat (constCage (n := n₂) m)) :
    WeakMapOn φ (rankRetractCaged (constCage m) f₁).1.1 g.1.1 ↔
      WeakMapOn φ f₁.1 (jmathCaged (constCage m) g).1 :=
  weakMapOn_rankRetract_constCage_iff m ((isPolymatroidRank_def f₁.1).mp f₁.2).2.1 g.1.2 g.2

/-- Constant-cage M-convex retraction commutes with relabeling along any ground-set bijection
`e : Fin n₁ ≃ Fin n₂`. -/
theorem constCage_reindex_comm {n₁ n₂ : ℕ} (m : ℕ) (e : Fin n₁ ≃ Fin n₂)
    (J : Set (Fin n₁ → ℕ)) :
    retract (constCage m) ((fun α ↦ α ∘ e.symm) '' J) =
      (fun α ↦ α ∘ e.symm) '' retract (constCage m) J := by
  let reidx : (Fin n₁ → ℕ) ≃o (Fin n₂ → ℕ) :=
    { toFun := fun α ↦ α ∘ e.symm
      invFun := fun β ↦ β ∘ e
      left_inv := fun α ↦ by ext i; simp
      right_inv := fun β ↦ by ext j; simp
      map_rel_iff' := fun {α β} ↦
        ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ h (e.symm j)⟩ }
  have hkproj : ∀ α : Fin n₁ → ℕ, kproj (constCage m) (reidx α) = reidx (kproj (constCage m) α) :=
    fun α ↦ by ext j; simp [reidx]
  have hP : kprojSet (constCage m) (reidx '' J) = reidx '' kprojSet (constCage m) J := by
    ext y
    simp only [mem_kprojSet_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨kproj (constCage m) α, ⟨α, hα, rfl⟩, (hkproj α).symm⟩
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨reidx α, ⟨α, hα, rfl⟩, hkproj α⟩
  have hreidx_img : (fun α ↦ α ∘ e.symm) '' J = reidx '' J := rfl
  have hreidx_ret : (fun α ↦ α ∘ e.symm) '' retract (constCage m) J =
      reidx '' retract (constCage m) J := rfl
  ext y
  rw [hreidx_img, hreidx_ret, mem_retract_iff, hP]
  constructor
  · intro hy
    obtain ⟨x, hxP, rfl⟩ := hy.prop
    refine ⟨x, mem_retract_iff.mpr ⟨hxP, fun z hz hxz ↦ ?_⟩, rfl⟩
    exact reidx.map_rel_iff.mp (hy.2 ⟨z, hz, rfl⟩ (reidx.map_rel_iff.mpr hxz))
  · rintro ⟨x, hxRet, rfl⟩
    have hx := mem_retract_iff.mp hxRet
    refine ⟨⟨x, hx.prop, rfl⟩, fun w hw hxw ↦ ?_⟩
    obtain ⟨z, hzP, rfl⟩ := hw
    exact reidx.map_rel_iff.mpr (hx.2 hzP (reidx.map_rel_iff.mp hxw))

/-- Constant-cage rank-function retraction commutes with relabeling along any ground-set
bijection `e : Fin n₁ ≃ Fin n₂`. -/
theorem rankRetract_constCage_equiv {n₁ n₂ : ℕ} (m : ℕ) (e : Fin n₁ ≃ Fin n₂)
    (f : Finset (Fin n₁) → ℕ) (X : Finset (Fin n₂)) :
    rankRetract (constCage m) (fun B ↦ f (Finset.univ.filter fun a ↦ e a ∈ B)) X =
      rankRetract (constCage m) f (Finset.univ.filter fun a ↦ e a ∈ X) := by
  let pre : Finset (Fin n₂) → Finset (Fin n₁) := fun B ↦ Finset.univ.filter fun a ↦ e a ∈ B
  let img : Finset (Fin n₁) → Finset (Fin n₂) := fun A ↦ Finset.univ.filter fun b ↦ e.symm b ∈ A
  have hpre_img : ∀ A, pre (img A) = A := fun A ↦ by ext a; simp [pre, img]
  have hcard : ∀ (B₁ B₂ : Finset (Fin n₂)),
      (B₁ \ B₂).card = (pre B₁ \ pre B₂).card := fun B₁ B₂ ↦ by
    refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_sdiff] at hb ⊢
      simp [pre, hb.1, hb.2]
    · intro b₁ _ b₂ _ h
      exact e.symm.injective h
    · intro a ha
      rw [Finset.mem_sdiff] at ha
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨e a, Finset.mem_sdiff.mpr ⟨ha.1, ha.2⟩, e.symm_apply_apply a⟩
  refine le_antisymm ?_ ?_
  · refine (le_rankRetract_iff (constCage m) f).mpr fun Y₁ hY₁ ↦ ?_
    have himg_sub : img Y₁ ⊆ X := by
      intro b hb
      have ha : e.symm b ∈ pre X := hY₁ (Finset.mem_filter.mp hb).2
      simpa [pre] using ha
    calc
      rankRetract (constCage m) (fun B ↦ f (pre B)) X ≤
          f (pre (img Y₁)) + vecSum (constCage m) (X \ img Y₁) :=
        rankRetract_le (constCage m) (fun B ↦ f (pre B)) himg_sub
      _ = f Y₁ + vecSum (constCage m) (pre X \ Y₁) := by
        rw [hpre_img Y₁, vecSum_constCage, vecSum_constCage, hcard X (img Y₁), hpre_img Y₁]
  · refine (le_rankRetract_iff (constCage m) (fun B ↦ f (pre B))).mpr fun Y₂ hY₂ ↦ ?_
    have hpre_sub : pre Y₂ ⊆ pre X := fun a ha ↦ by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hY₂ ha.2⟩
    calc
      rankRetract (constCage m) f (pre X) ≤
          f (pre Y₂) + vecSum (constCage m) (pre X \ pre Y₂) :=
        rankRetract_le (constCage m) f hpre_sub
      _ = f (pre Y₂) + vecSum (constCage m) (X \ Y₂) := by
        rw [vecSum_constCage, vecSum_constCage, hcard X Y₂]

end ConstantCage

end

end Papers.arxiv_2608_17130
