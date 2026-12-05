module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.Examples

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5.2: Extended Subnetworks and Global Heteroclinic Connections

Formalizes the extended invariant subnetworks and global heteroclinic connections for
`simplexSimplexHeteroclinicVF` in Section 5.2 (`paper1_revision.tex:870-878`) of *Design of
Hierarchical Excitable Networks* (`arXiv:2603.06157v2`). Copy equilibria and lower-level realization
continue in `Papers.arxiv_2603_06157.HeteroclinicModCopies`, and superstructure non-connection
and full two-plane realization theorems follow in
`Papers.arxiv_2603_06157.HeteroclinicModRealization`.

## Main declarations

* `extSubNetwork`, `extSubNetwork_def`, `mem_extSubNetwork_iff`, `subNetwork_subset_extSubNetwork`,
  `extSubNetwork_nonempty`, `extSubNetwork_pairwise_disjoint`,
  `simplexSimplexHeteroclinicVF_extSubNetwork_invariant`: extended invariant subnetworks
  `extSubNetwork a α ε j` allowing `x^l_i ∈ {0, 1}` for `l ≠ j`.
* `simplexSimplexHeteroclinicVF_hasHeteroclinicConn`,
  `simplexSimplexHeteroclinicVF_hasHeteroclinicConn_of_adj`: global heteroclinic connections
  `[extSubNetwork a α ε j → extSubNetwork a α ε k]`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section ExtendedSubnetworks

/-- Extended `j`-th heteroclinic subnetwork (`paper1_revision.tex:877`), allowing inactive
substructure coordinates `x^l_i` (`l ≠ j`) to take values in `{0, 1}` rather than only `0`. -/
noncomputable def extSubNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) (j : Fin N) : Set (HierSpace N n) :=
  {x : HierSpace N n | superProj x = basisVec j ∧
    (∀ l ≠ j, ∀ i, x (Sum.inr ⟨l, i⟩) = 0 ∨ x (Sum.inr ⟨l, i⟩) = 1) ∧
    sliceEmbed j (subProj x j) ∈ subNetwork a α ε 1 1 1 j}

/-- Definitional unfolding of `extSubNetwork`. -/
lemma extSubNetwork_def {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) (j : Fin N) :
    extSubNetwork a α ε j =
      {x : HierSpace N n | superProj x = basisVec j ∧
        (∀ l ≠ j, ∀ i, x (Sum.inr ⟨l, i⟩) = 0 ∨ x (Sum.inr ⟨l, i⟩) = 1) ∧
        sliceEmbed j (subProj x j) ∈ subNetwork a α ε 1 1 1 j} :=
  rfl

/-- Membership characterization for `extSubNetwork`. -/
@[simp]
theorem mem_extSubNetwork_iff {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε : ℝ} {j : Fin N} {x : HierSpace N n} :
    x ∈ extSubNetwork a α ε j ↔
      superProj x = basisVec j ∧
        (∀ l ≠ j, ∀ i, x (Sum.inr ⟨l, i⟩) = 0 ∨ x (Sum.inr ⟨l, i⟩) = 1) ∧
        sliceEmbed j (subProj x j) ∈ subNetwork a α ε 1 1 1 j :=
  .rfl

/-- The original subnetwork `subNetwork a α ε 1 1 1 j` is contained in `extSubNetwork a α ε j`. -/
theorem subNetwork_subset_extSubNetwork {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) (j : Fin N) :
    subNetwork a α ε 1 1 1 j ⊆ extSubNetwork a α ε j := by
  intro x hx
  rcases subNetwork_subset_affineSlice a α ε 1 1 1 j hx with ⟨y, rfl⟩
  refine ⟨superProj_sliceEmbed j y, fun l hlj i ↦ Or.inl (sliceEmbed_inr_of_ne hlj y i), ?_⟩
  simpa using hx

/-- `extSubNetwork a α ε j` is non-empty whenever `0 < n j`. -/
theorem extSubNetwork_nonempty {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) (j : Fin N) (hn : 0 < n j) :
    (extSubNetwork a α ε j).Nonempty :=
  (subNetwork_nonempty a α ε 1 1 1 j hn).mono (subNetwork_subset_extSubNetwork a α ε j)

/-- For distinct `j ≠ k`, `extSubNetwork a α ε j` and `extSubNetwork a α ε k` are disjoint. -/
theorem extSubNetwork_pairwise_disjoint {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) :
    Pairwise (fun j k ↦ Disjoint (extSubNetwork a α ε j) (extSubNetwork a α ε k)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  have hj := (mem_extSubNetwork_iff.mp hxj).1
  have hk := (mem_extSubNetwork_iff.mp hxk).1
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) (hj.symm.trans hk)
  simp [hjk] at hcomp

/-- Flow invariance of `extSubNetwork a α ε j` under `simplexSimplexHeteroclinicVF a α ε`
(`paper1_revision.tex:877`). -/
theorem simplexSimplexHeteroclinicVF_extSubNetwork_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} {j : Fin N}
    (hα : ∀ i, α j i i = 0) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    IsFlowInvariant (simplexSimplexHeteroclinicVF a α ε) (extSubNetwork a α ε j) := by
  classical
  intro J γ hmax h0 t ht
  have h0' := mem_extSubNetwork_iff.mp h0
  let c : ∀ l : Fin N, Fin (n l) → ℝ :=
    fun l i ↦ if l = j then 0 else γ 0 (Sum.inr ⟨l, i⟩)
  have hc : ∀ l i, c l i = 0 ∨ c l i = 1 := fun l i ↦ by
    by_cases hlj : l = j <;> simp [c, hlj, h0'.2.1]
  have hslice_inv := simplexSimplexHeteroclinicVF_extSlice_invariant ha α hε0 hε2 j c hc
    J γ hmax ⟨h0'.1, fun l hlj i ↦ by simp [c, hlj]⟩
  refine mem_extSubNetwork_iff.mpr ⟨(hslice_inv t ht).1, fun l hlj i ↦ ?_, ?_⟩
  · have heq := (hslice_inv t ht).2 l hlj i
    simp only [c, hlj, ↓reduceIte] at heq
    rw [heq]; exact h0'.2.1 l hlj i
  · let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun s ↦ subProj (γ s) j
    have hη_ic : IsIntegralCurve (fun y ↦ (1 : ℝ) • simplexVF (α j) y) J η := by
      refine ⟨hmax.1.1, hmax.1.2.1, hmax.1.2.2.1, fun s hs ↦ ?_⟩
      let P : HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin (n j)) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ subProj x j, map_add' := fun _ _ ↦ by ext i; simp
            map_smul' := fun _ _ ↦ by ext i; simp }
      refine (P.hasFDerivAt.comp_hasDerivAt s (hmax.1.2.2.2 s hs)).congr_deriv ?_
      ext i
      have hb1 : subBumpFn ε j (superProj (γ s)) = 1 := by
        rw [(hslice_inv s hs).1, subBumpFn_basisVec_self]
      change simplexSimplexHeteroclinicVF a α ε (γ s) (Sum.inr ⟨j, i⟩) =
        ((1 : ℝ) • simplexVF (α j) (η s)) i
      rw [simplexSimplexHeteroclinicVF_inr, hb1]; simp [η]
    have hη_max : IsMaximalIntegralCurve (fun y ↦ (1 : ℝ) • simplexVF (α j) y) J η := by
      refine ⟨hη_ic, fun J' η' hη' hη'0 s hs ↦ ?_⟩
      let c₀ : HierSpace N n := WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl l => if l = j then 1 else 0
        | Sum.inr ⟨l, i⟩ => if l = j then 0 else c l i
      let T : EuclideanSpace ℝ (Fin (n j)) →L[ℝ] HierSpace N n :=
        LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ WithLp.toLp 2 fun idx ↦
              match idx with
              | Sum.inl _ => 0
              | Sum.inr ⟨l, i⟩ => if h : l = j then y (h ▸ i) else 0
            map_add' := fun _ _ ↦ by
              ext idx; rcases idx with _ | ⟨l, i⟩; · simp
              · by_cases h : l = j <;> simp [h]
            map_smul' := fun _ _ ↦ by
              ext idx; rcases idx with _ | ⟨l, i⟩; · simp
              · by_cases h : l = j <;> simp [h] }
      let γ' : ℝ → HierSpace N n := fun r ↦ c₀ + T (η' r)
      have hγ'_ic : IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J' γ' := by
        refine ⟨hη'.1, hη'.2.1, hη'.2.2.1, fun r hr ↦ ?_⟩
        refine ((T.hasFDerivAt.comp_hasDerivAt r (hη'.2.2.2 r hr)).const_add c₀).congr_deriv ?_
        have hsup : superProj (γ' r) = basisVec j := by ext l; simp [γ', c₀, T]
        ext idx; rcases idx with l | ⟨l, i⟩
        · rw [simplexSimplexHeteroclinicVF_inl, hsup, simplexVF_basisVec ha]; simp [T]
        · by_cases hlj : l = j
          · subst hlj
            have hb1 : subBumpFn ε l (superProj (γ' r)) = 1 := by
              rw [hsup, subBumpFn_basisVec_self]
            have hsub : subProj (γ' r) l = η' r := by ext m; simp [γ', c₀, T]
            rw [simplexSimplexHeteroclinicVF_inr, hb1, hsub,
              show γ' r (Sum.inr ⟨l, i⟩) = η' r i by simp [γ', c₀, T]]
            simp [T]
          · have hb0 : subBumpFn ε l (superProj (γ' r)) = 0 :=
              hsup ▸ subBumpFn_basisVec_of_ne hε0 hε2 hlj
            rw [simplexSimplexHeteroclinicVF_inr, hb0,
              show γ' r (Sum.inr ⟨l, i⟩) = c l i by simp [γ', c₀, T, hlj]]
            rcases hc l i with h_zero | h_one
            · simp [T, hlj, h_zero]
            · simp [T, hlj, h_one]
      have hγ'0 : γ' 0 = γ 0 := by
        ext idx; rcases idx with l | ⟨l, i⟩
        · have hsup := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) h0'.1
          simp only [γ', c₀, T, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, add_zero]
          simpa [superProj_apply, basisVec_apply] using hsup.symm
        · by_cases hlj : l = j
          · subst hlj
            simpa [γ', c₀, T, η] using congrArg (fun v : EuclideanSpace ℝ (Fin (n l)) ↦ v i) hη'0
          · simp [γ', c₀, T, c, hlj]
      exact hmax.2 J' γ' hγ'_ic hγ'0 hs
    exact subNetwork_flowInvariant ha hε0 1 1 1 j hα J (fun s ↦ sliceEmbed j (η s))
      ((sliceEmbed_isMaximalIntegralCurve_iff ha α hε0 1 1 1 j).mpr hη_max) h0'.2.2 t ht

end ExtendedSubnetworks

section HeteroclinicConnections

@[fun_prop]
private lemma continuous_hierCoord {N : ℕ} {n : Fin N → ℕ} (idx : HierIdx N n) :
    Continuous fun x : HierSpace N n ↦ x idx :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n) idx).continuous

@[fun_prop]
private lemma continuous_hierSubBump {N : ℕ} {n : Fin N → ℕ} {ε : ℝ} (hε0 : 0 < ε) (l : Fin N) :
    Continuous fun x : HierSpace N n ↦ subBumpFn ε l (superProj x) :=
  (subBumpFn_contDiff (m := 1) hε0 l).continuous.comp (superProj_contDiff (m := 1)).continuous

private noncomputable def bumpLogisticFactor {N : ℕ} {n : Fin N → ℕ} (ε c : ℝ)
    (p : Fin N) (q : Fin (n p)) (x : HierSpace N n) : ℝ :=
  c * x (Sum.inr ⟨p, q⟩) *
    ((1 + x (Sum.inr ⟨p, q⟩)) * subBumpFn ε p (superProj x) - (1 - subBumpFn ε p (superProj x)))

@[fun_prop]
private lemma continuous_bumpLogisticFactor {N : ℕ} {n : Fin N → ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (c : ℝ) (p : Fin N) (q : Fin (n p)) :
    Continuous (bumpLogisticFactor (N := N) (n := n) ε c p q) := by
  unfold bumpLogisticFactor; fun_prop

private lemma hasDerivAt_hierInr {N : ℕ} {n : Fin N → ℕ} {f : HierSpace N n → HierSpace N n}
    {I : Set ℝ} {δ : ℝ → HierSpace N n} (hδ : IsIntegralCurve f I δ)
    (p : Fin N) (q : Fin (n p)) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ δ r (Sum.inr ⟨p, q⟩)) (f (δ s) (Sum.inr ⟨p, q⟩)) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
    (Sum.inr (⟨p, q⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt s (hδ.2.2.2 s hs)

private noncomputable def heteroclinicCorner {N : ℕ} {n : Fin N → ℕ}
    (X₀ : EuclideanSpace ℝ (Fin N)) (j k : Fin N) (i₀ : Fin (n j)) (m₀ : Fin (n k)) (v : ℝ) :
    HierSpace N n :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl l => X₀ l
    | Sum.inr ⟨l, m⟩ =>
        if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨j, i₀⟩ then 1
        else if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨k, m₀⟩ then v
        else 0

@[simp]
private lemma superProj_heteroclinicCorner {N : ℕ} {n : Fin N → ℕ}
    (X₀ : EuclideanSpace ℝ (Fin N)) (j k : Fin N) (i₀ : Fin (n j)) (m₀ : Fin (n k)) (v : ℝ) :
    superProj (heteroclinicCorner X₀ j k i₀ m₀ v) = X₀ := by
  ext l; simp [heteroclinicCorner]

private lemma simplexSimplexHeteroclinicVF_inr_single {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) {p : Fin N} {q : Fin (n p)} (hα : α p q q = 0)
    {x : HierSpace N n} (hzero : ∀ m ≠ q, x (Sum.inr ⟨p, m⟩) = 0) :
    simplexSimplexHeteroclinicVF a α ε x (Sum.inr ⟨p, q⟩) =
      x (Sum.inr ⟨p, q⟩) * (1 - x (Sum.inr ⟨p, q⟩)) *
        ((1 + x (Sum.inr ⟨p, q⟩)) * subBumpFn ε p (superProj x) -
          (1 - subBumpFn ε p (superProj x))) := by
  have hnorm : ‖subProj x p‖ ^ 2 = x (Sum.inr ⟨p, q⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single q]
    · simp
    · intro m _ hmq; simp [hzero m hmq]
    · intro hq; exact False.elim (hq (Finset.mem_univ _))
  have hsum : ∑ m : Fin (n p), α p m q * (subProj x p m) ^ 2 = 0 := by
    rw [Finset.sum_eq_single q]
    · simp [hα]
    · intro m _ hmq; simp [hzero m hmq]
    · intro hq; exact False.elim (hq (Finset.mem_univ _))
  rw [simplexSimplexHeteroclinicVF_inr, simplexVF_apply, subProj_apply, hnorm, hsum, add_zero]
  ring

private lemma heteroclinic_scaled_curve_props {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hα_diag : ∀ l i, α l i i = 0) {ε : ℝ} (hε0 : 0 < ε)
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k))
    {X : ℝ → EuclideanSpace ℝ (Fin N)} (hX_ic : IsIntegralCurve (simplexVF a) univ X)
    (c : ℝ) {I : Set ℝ} {δ : ℝ → HierSpace N n}
    (hδ : IsIntegralCurve (fun x ↦ c • simplexSimplexHeteroclinicVF a α ε x) I δ)
    (hδ0 : δ 0 = heteroclinicCorner (X 0) j k i₀ m₀ (1 / 2)) :
    ∀ t ∈ I,
      superProj (δ t) = X (c * t) ∧
      δ t (Sum.inr ⟨j, i₀⟩) = 1 ∧
      0 < δ t (Sum.inr ⟨k, m₀⟩) ∧ δ t (Sum.inr ⟨k, m₀⟩) < 1 ∧
      ∀ (l : Fin N) (m : Fin (n l)),
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
        δ t (Sum.inr ⟨l, m⟩) = 0 := by
  have hsuper_ic : IsIntegralCurve (fun v ↦ c • simplexVF a v) I (fun t ↦ superProj (δ t)) := by
    refine ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun t ht ↦ ?_⟩
    let P : HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      LinearMap.toContinuousLinearMap
        { toFun := superProj, map_add' := fun _ _ ↦ by ext l; simp
          map_smul' := fun _ _ ↦ by ext l; simp }
    refine (P.hasFDerivAt.comp_hasDerivAt t (hδ.2.2.2 t ht)).congr_deriv ?_
    ext l; simp [P]
  have hsuper_eq : ∀ t ∈ I, superProj (δ t) = X (c * t) := fun t ht ↦
    eqOn_inter_of_isIntegralCurve_of_contDiff
      ((contDiff_const (c := c)).smul (simplexVF_contDiff a)) hsuper_ic
      ⟨isOpen_univ, ordConnected_univ, mem_univ _, fun s _ ↦
        (hX_ic.2.2.2 (c * s) (mem_univ _)).scomp s (by simpa using (hasDerivAt_id' s).const_mul c)⟩
      (by simp [hδ0]) ⟨ht, mem_univ _⟩
  have hδ_cont : ContinuousOn δ I := fun t ht ↦ (hδ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hzero : ∀ t ∈ I, ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      δ t (Sum.inr ⟨l, m⟩) = 0 := by
    intro t ht l m h1 h2
    have hsub : Continuous fun x : HierSpace N n ↦ subProj x l :=
      (subProj_contDiff (m := 1) l).continuous
    have hnorm : Continuous fun x : HierSpace N n ↦ ‖subProj x l‖ ^ 2 := hsub.norm.pow 2
    have hsum : Continuous fun x : HierSpace N n ↦ ∑ q : Fin (n l), α l q m * (subProj x l q) ^ 2 :=
      continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n l)) q).continuous.comp hsub).pow 2)
    let g₀ : HierSpace N n → ℝ := fun x ↦
      c * ((1 - ‖subProj x l‖ ^ 2 + ∑ q : Fin (n l), α l q m * (subProj x l q) ^ 2) *
        subBumpFn ε l (superProj x) -
          (1 - subBumpFn ε l (superProj x)) * (1 - x (Sum.inr ⟨l, m⟩)))
    have hg₀ : Continuous g₀ := by fun_prop
    have hderiv : ∀ s ∈ I,
        HasDerivAt (fun r ↦ δ r (Sum.inr ⟨l, m⟩)) (g₀ (δ s) * δ s (Sum.inr ⟨l, m⟩)) s := by
      intro s hs
      refine (hasDerivAt_hierInr hδ l m hs).congr_deriv ?_
      rw [PiLp.smul_apply, smul_eq_mul, simplexSimplexHeteroclinicVF_inr, simplexVF_apply,
        subProj_apply]
      dsimp only [g₀]; ring
    exact eq_zero_of_hasDerivAt_eq_mul hδ.2.1 hδ.2.2.1 (hg₀.comp_continuousOn hδ_cont)
      hderiv (by rw [hδ0]; simp [heteroclinicCorner, h1, h2]) t ht
  have hj_deriv : ∀ s ∈ I,
      HasDerivAt (fun r ↦ 1 - δ r (Sum.inr ⟨j, i₀⟩))
        (bumpLogisticFactor ε (-c) j i₀ (δ s) * (1 - δ s (Sum.inr ⟨j, i₀⟩))) s := by
    intro s hs
    refine ((hasDerivAt_hierInr hδ j i₀ hs).const_sub 1).congr_deriv ?_
    have hs_single := simplexSimplexHeteroclinicVF_inr_single a α ε (hα_diag j i₀)
      (fun m hmi ↦ hzero s hs j m (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
        (fun h ↦ hjk (Sigma.ext_iff.mp h).1))
    rw [PiLp.smul_apply, smul_eq_mul, hs_single]; dsimp only [bumpLogisticFactor]; ring
  have hj_eq : ∀ t ∈ I, δ t (Sum.inr ⟨j, i₀⟩) = 1 := fun t ht ↦ by
    have hwt := eq_zero_of_hasDerivAt_eq_mul hδ.2.1 hδ.2.2.1
      ((continuous_bumpLogisticFactor hε0 (-c) j i₀).comp_continuousOn hδ_cont)
      hj_deriv (by simp [hδ0, heteroclinicCorner]) t ht
    linarith
  have hk_bounds : ∀ t ∈ I, 0 < δ t (Sum.inr ⟨k, m₀⟩) ∧ δ t (Sum.inr ⟨k, m₀⟩) < 1 := by
    let g₁ : HierSpace N n → ℝ := fun x ↦
      c * (1 - x (Sum.inr ⟨k, m₀⟩)) * ((1 + x (Sum.inr ⟨k, m₀⟩)) * subBumpFn ε k (superProj x) -
        (1 - subBumpFn ε k (superProj x)))
    have hg₁ : Continuous g₁ := by fun_prop
    have hjk_sig : (⟨k, m₀⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ := fun h ↦
      hjk (Sigma.ext_iff.mp h).1.symm
    have hs_single : ∀ s ∈ I, simplexSimplexHeteroclinicVF a α ε (δ s) (Sum.inr ⟨k, m₀⟩) =
        δ s (Sum.inr ⟨k, m₀⟩) * (1 - δ s (Sum.inr ⟨k, m₀⟩)) *
          ((1 + δ s (Sum.inr ⟨k, m₀⟩)) * subBumpFn ε k (superProj (δ s)) -
            (1 - subBumpFn ε k (superProj (δ s)))) := fun s hs ↦
      simplexSimplexHeteroclinicVF_inr_single a α ε (hα_diag k m₀)
        (fun m hmk ↦ hzero s hs k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2)))
    have hderiv₁ : ∀ s ∈ I,
        HasDerivAt (fun r ↦ δ r (Sum.inr ⟨k, m₀⟩)) (g₁ (δ s) * δ s (Sum.inr ⟨k, m₀⟩)) s := by
      intro s hs
      refine (hasDerivAt_hierInr hδ k m₀ hs).congr_deriv ?_
      rw [PiLp.smul_apply, smul_eq_mul, hs_single s hs]; dsimp only [g₁]; ring
    have hderiv₂ : ∀ s ∈ I,
        HasDerivAt (fun r ↦ 1 - δ r (Sum.inr ⟨k, m₀⟩))
          (bumpLogisticFactor ε (-c) k m₀ (δ s) * (1 - δ s (Sum.inr ⟨k, m₀⟩))) s := by
      intro s hs
      refine ((hasDerivAt_hierInr hδ k m₀ hs).const_sub 1).congr_deriv ?_
      rw [PiLp.smul_apply, smul_eq_mul, hs_single s hs]; dsimp only [bumpLogisticFactor]; ring
    have hpos_all := pos_of_hasDerivAt_eq_mul hδ.2.1 hδ.2.2.1 (hg₁.comp_continuousOn hδ_cont)
      hderiv₁ (by simp [hδ0, heteroclinicCorner, hjk_sig])
    have hlt_all := pos_of_hasDerivAt_eq_mul hδ.2.1 hδ.2.2.1
      ((continuous_bumpLogisticFactor hε0 (-c) k m₀).comp_continuousOn hδ_cont)
      hderiv₂ (by simp [hδ0, heteroclinicCorner, hjk_sig]; norm_num)
    exact fun t ht ↦ ⟨hpos_all t ht, sub_pos.mp (hlt_all t ht)⟩
  exact fun t ht ↦ ⟨hsuper_eq t ht, hj_eq t ht, (hk_bounds t ht).1, (hk_bounds t ht).2, hzero t ht⟩

private lemma heteroclinic_halfline_subset {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hα_diag : ∀ l i, α l i i = 0) {ε : ℝ} (hε0 : 0 < ε)
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k))
    {X : ℝ → EuclideanSpace ℝ (Fin N)} (hX_ic : IsIntegralCurve (simplexVF a) univ X)
    {RX : ℝ} (hRX_nn : 0 ≤ RX) (hRX : ∀ s : ℝ, ‖X s‖ ≤ RX) (c : ℝ) :
    let x₀ := heteroclinicCorner (X 0) j k i₀ m₀ (1 / 2)
    let f := fun x : HierSpace N n ↦ c • simplexSimplexHeteroclinicVF a α ε x
    ∃ (J : Set ℝ) (γ : ℝ → HierSpace N n),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, HasDerivAt γ (f (γ t)) t) ∧
      (∀ I δ, IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, HasDerivAt δ (f (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      Ici (0 : ℝ) ⊆ J := by
  intro x₀ f
  have hf_cont : ContDiff ℝ 1 f :=
    (contDiff_const (c := c)).smul (simplexSimplexHeteroclinicVF_contDiff a α hε0)
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, huniq_Ico, -⟩ :=
    exists_maximalSolution_univ hf_cont x₀
  have htrap : ∀ (T : ℝ) (η : ℝ → HierSpace N n), 0 < T → η 0 = x₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt η (f (η t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, η t ∈ closedBall 0 (Real.sqrt (RX ^ 2 + 2)) := by
    intro T η hT hη0 hη_ic t ht
    obtain ⟨hIco_sub, hEq⟩ := huniq_Ico T η hT hη0 hη_ic
    have hprops := heteroclinic_scaled_curve_props hα_diag hε0 hjk i₀ m₀ hX_ic c
      ⟨hJ_open, hJ_ord, h0J, hγ_sol⟩ hγ0 t (hIco_sub ht)
    rw [hEq ht, mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hsup : (∑ l : Fin N, ‖γ t (Sum.inl l)‖ ^ 2) ≤ RX ^ 2 := by
      have heq : (∑ l : Fin N, ‖γ t (Sum.inl l)‖ ^ 2) = ‖superProj (γ t)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [heq, hprops.1]
      exact sq_le_sq' (by linarith [norm_nonneg (X (c * t))]) (hRX (c * t))
    have hsub : (∑ p : Σ l : Fin N, Fin (n l), ‖γ t (Sum.inr p)‖ ^ 2) ≤ 2 := by
      calc (∑ p : Σ l : Fin N, Fin (n l), ‖γ t (Sum.inr p)‖ ^ 2)
          ≤ ∑ p : Σ l : Fin N, Fin (n l),
              ((if p = ⟨j, i₀⟩ then (1 : ℝ) else 0) + (if p = ⟨k, m₀⟩ then 1 else 0)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rcases p with ⟨l, m⟩
            by_cases h1 : (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨j, i₀⟩
            · obtain ⟨rfl, hm⟩ := Sigma.ext_iff.mp h1; cases eq_of_heq hm
              simp [hprops.2.1]; split_ifs <;> norm_num
            · by_cases h2 : (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨k, m₀⟩
              · obtain ⟨rfl, hm⟩ := Sigma.ext_iff.mp h2; cases eq_of_heq hm
                simp only [h1, ↓reduceIte, zero_add, Real.norm_eq_abs, sq_abs]
                nlinarith [hprops.2.2.1, hprops.2.2.2.1]
              · simp [h1, h2, hprops.2.2.2.2 l m h1 h2]
        _ = 2 := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    linarith
  obtain ⟨γ_fwd, hγfwd_0, hγfwd_sol, -⟩ :=
    existsUnique_globalForward_of_compactTrapping hf_cont (isCompact_closedBall 0 _) htrap
  exact ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, fun t ht ↦
    (huniq_Ico (t + 1) γ_fwd (by linarith [show 0 ≤ t from ht]) hγfwd_0
      (fun r hr ↦ (hγfwd_sol r hr.1).2.hasDerivWithinAt)).1 ⟨ht, by linarith⟩⟩

private lemma heteroclinic_global_domain {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hα_diag : ∀ l i, α l i i = 0) {ε : ℝ} (hε0 : 0 < ε)
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k))
    {X : ℝ → EuclideanSpace ℝ (Fin N)} (hX_ic : IsIntegralCurve (simplexVF a) univ X)
    (hX_bot : Tendsto X atBot (𝓝 (basisVec j))) (hX_top : Tendsto X atTop (𝓝 (basisVec k))) :
    ∃ γ : ℝ → HierSpace N n,
      IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) univ γ ∧
      γ 0 = heteroclinicCorner (X 0) j k i₀ m₀ (1 / 2) := by
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦
    (hX_ic.2.2.2 t (mem_univ _)).continuousAt
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hX_top 1 one_pos)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hX_bot 1 one_pos)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hX_cont.norm.continuousOn).bddAbove
  let RX : ℝ := max M (max (‖basisVec j‖ + 1) (‖basisVec k‖ + 1))
  have hRX_nn : 0 ≤ RX := le_trans (by positivity) (le_max_right _ _)
  have hRX : ∀ t : ℝ, ‖X t‖ ≤ RX := fun t ↦ by
    have htri : ∀ x₀ : EuclideanSpace ℝ (Fin N), dist (X t) x₀ < 1 → ‖X t‖ ≤ ‖x₀‖ + 1 :=
      fun x₀ hd ↦ calc ‖X t‖ = ‖(X t - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖X t - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by rw [← dist_eq_norm]; linarith
    rcases le_total t (min T₂ T₁) with hta | hat
    · exact (htri _ (hT₂ t (hta.trans (min_le_left _ _)))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rcases le_total t (max T₂ T₁) with htb | hbt
      · exact (hM ⟨t, ⟨hat, htb⟩, rfl⟩).trans (le_max_left _ _)
      · exact (htri _ (hT₁ t ((le_max_right T₂ T₁).trans hbt))).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨J, γ, _, _, _, hγ0, hγ_sol, huniq_open, hIci_sub⟩ :=
    heteroclinic_halfline_subset hα_diag hε0 hjk i₀ m₀ hX_ic hRX_nn hRX 1
  obtain ⟨J_neg, γ_neg, hJn_open, hJn_ord, h0Jn, hγn0, hγn_sol, _, hIci_neg⟩ :=
    heteroclinic_halfline_subset hα_diag hε0 hjk i₀ m₀ hX_ic hRX_nn hRX (-1)
  have hIic_sub : Iic (0 : ℝ) ⊆ J := by
    let J_rev : Set ℝ := (fun t : ℝ ↦ -t) ⁻¹' J_neg
    let γ_rev : ℝ → HierSpace N n := fun t ↦ γ_neg (-t)
    have hJrev_sub : J_rev ⊆ J :=
      (huniq_open J_rev γ_rev (hJn_open.preimage continuous_neg)
        ⟨fun a ha b hb x hx ↦ hJn_ord.out hb ha ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩
        (by simpa [J_rev] using h0Jn) (by simpa [γ_rev] using hγn0) fun t ht ↦ by
        change HasDerivAt (γ_neg ∘ Neg.neg) _ t
        simpa using (hγn_sol (-t) ht).scomp t (hasDerivAt_neg t)).1
    exact fun t ht ↦ hJrev_sub (hIci_neg (neg_nonneg.mpr ht))
  have hJ_univ : J = univ := by
    ext t; refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · exact hIci_sub ht
    · exact hIic_sub ht
  exact ⟨γ, ⟨⟨isOpen_univ, ordConnected_univ, mem_univ _, fun t _ ↦ by
    simpa using hγ_sol t (hJ_univ ▸ mem_univ t)⟩, fun J' δ hδ hδ0 ↦
    (huniq_open J' δ hδ.1 hδ.2.1 hδ.2.2.1 (hδ0.trans hγ0)
      fun t ht ↦ by simpa using hδ.2.2.2 t ht).1.trans (by rw [hJ_univ])⟩, hγ0⟩

private lemma tendsto_one_of_logistic_growth {u r : ℝ → ℝ} {s₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hu_pos : ∀ s, 0 < u s) (hu_lt : ∀ s, u s < 1)
    (hu_deriv : ∀ s ∈ Ici s₀, HasDerivAt u (u s * (1 - u s) * r s) s)
    (hr_ge : ∀ s ∈ Ici s₀, c₀ ≤ r s) :
    Tendsto u atTop (𝓝 1) := by
  have hu_mono : MonotoneOn u (Ici s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s₀)
      (fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Ici s₀ := interior_subset hs
    rw [(hu_deriv s hs').deriv]
    have h1 : 0 < u s := hu_pos s
    have h2 : 0 < 1 - u s := sub_pos.mpr (hu_lt s)
    have h3 : 0 < r s := hc₀.trans_le (hr_ge s hs')
    positivity
  let w : ℝ → ℝ := fun s ↦ 1 - u s
  let μ : ℝ := u s₀ * c₀
  have hμ : 0 < μ := mul_pos (hu_pos s₀) hc₀
  have hbound : ∀ s ≥ s₀, w s ≤ w s₀ * Real.exp (-μ * (s - s₀)) := fun s hs ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := μ)
      (fun r hr ↦ ((hu_deriv r hr).const_sub 1).continuousAt.continuousWithinAt)
      (fun r hr ↦ ((hu_deriv r hr).const_sub 1).hasDerivWithinAt)
      (fun q hq ↦ by
        have huq : u s₀ ≤ u q := hu_mono le_rfl hq hq
        have hwq : 0 < w q := sub_pos.mpr (hu_lt q)
        have hmul : μ * w q ≤ u q * w q * r q := by
          calc μ * w q = u s₀ * w q * c₀ := by dsimp only [μ]; ring
            _ ≤ u q * w q * r q :=
                mul_le_mul (mul_le_mul_of_nonneg_right huq hwq.le) (hr_ge q hq) hc₀.le
                  (mul_nonneg (hu_pos q).le hwq.le)
        dsimp only [w] at hmul ⊢; linarith) hs
  have hlim : Tendsto (fun s : ℝ ↦ w s₀ * Real.exp (-μ * (s - s₀))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ ↦ s - s₀) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s₀) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_neg_of_pos hμ) hsub)).const_mul (w s₀)
  have hw_lim : Tendsto w atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_ge_atTop s₀ |>.mono fun s _ ↦ (sub_pos.mpr (hu_lt s)).le)
      (eventually_ge_atTop s₀ |>.mono hbound)
  have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
  rw [← h10]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim).congr (fun s ↦ by simp [w])

private lemma tendsto_heteroclinicCorner {N : ℕ} {n : Fin N → ℕ}
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k))
    {F : Filter ℝ} {γ : ℝ → HierSpace N n}
    {X : ℝ → EuclideanSpace ℝ (Fin N)} {Xlim : EuclideanSpace ℝ (Fin N)} {u : ℝ → ℝ}
    (hsuper : ∀ t, superProj (γ t) = X t) (hX : Tendsto X F (𝓝 Xlim))
    (hj_eq : ∀ t, γ t (Sum.inr ⟨j, i₀⟩) = 1) (hu_eq : ∀ t, γ t (Sum.inr ⟨k, m₀⟩) = u t)
    (hu_lim : Tendsto u F (𝓝 1))
    (hzero : ∀ t, ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      γ t (Sum.inr ⟨l, m⟩) = 0) :
    Tendsto γ F (𝓝 (heteroclinicCorner Xlim j k i₀ m₀ 1)) := by
  have hpi : Tendsto (fun t idx ↦ γ t idx) F
      (𝓝 (fun idx : HierIdx N n ↦
        match idx with
        | Sum.inl l => Xlim l
        | Sum.inr ⟨l, m⟩ =>
            if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨j, i₀⟩ then 1
            else if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨k, m₀⟩ then 1
            else 0)) := by
    rw [tendsto_pi_nhds]
    rintro (l | ⟨l, m⟩)
    · have hev : (fun t ↦ γ t (Sum.inl l)) = fun t ↦ X t l := by
        ext t; have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) (hsuper t)
        simpa [superProj_apply] using h
      rw [hev]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).continuous.continuousAt.tendsto).comp hX
    · by_cases h1 : (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨j, i₀⟩
      · obtain ⟨rfl, hm⟩ := Sigma.ext_iff.mp h1; cases eq_of_heq hm
        simp only [↓reduceIte, hj_eq]; exact tendsto_const_nhds
      · by_cases h2 : (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨k, m₀⟩
        · obtain ⟨rfl, hm⟩ := Sigma.ext_iff.mp h2; cases eq_of_heq hm
          have hne : (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ := fun h ↦
            hjk (Sigma.ext_iff.mp h).1.symm
          simp only [hne, ↓reduceIte, hu_eq]; exact hu_lim
        · simp only [h1, ↓reduceIte, h2, hzero _ l m h1 h2]; exact tendsto_const_nhds
  exact (@PiLp.continuous_toLp 2 (HierIdx N n) (fun _ ↦ ℝ) _).continuousAt.tendsto.comp hpi

private lemma eq_of_mapClusterPt_of_tendsto' {X α : Type*} [TopologicalSpace X] [T2Space X]
    {F : Filter α} {u : α → X} {x y : X} (hx : MapClusterPt x F u)
    (hy : Tendsto u F (𝓝 y)) : x = y := by
  by_contra hxy
  obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hdisj⟩ := t2_separation hxy
  obtain ⟨a, haV, haU⟩ := ((hy.eventually (hV_open.mem_nhds hyV)).and_frequently
    ((mapClusterPt_iff_frequently.mp hx) U (hU_open.mem_nhds hxU))).exists
  exact hdisj.notMem_of_mem_left haU haV

/-- **Heteroclinic connections for the Section 5.2 modified system
(`paper1_revision.tex:870-878`)**: for `j ≠ k` with `a j j = a k k = 0`, `0 < a j k`,
`a k j < 0`, `α l i i = 0`, `0 < ε < 2`, `i₀ : Fin (n j)`, and `m₀ : Fin (n k)`, there exists a
global heteroclinic trajectory `[extSubNetwork a α ε j → extSubNetwork a α ε k]` under
`simplexSimplexHeteroclinicVF a α ε`. -/
theorem simplexSimplexHeteroclinicVF_hasHeteroclinicConn {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {j k : Fin N} (hjk : j ≠ k) (hpos : 0 < a j k) (hneg : a k j < 0)
    (i₀ : Fin (n j)) (m₀ : Fin (n k)) :
    HasHeteroclinicConn (simplexSimplexHeteroclinicVF a α ε)
      (extSubNetwork a α ε j) (extSubNetwork a α ε k) := by
  classical
  obtain ⟨X, hX_max, hX_bot, hX_top, _⟩ :=
    simplexVF_twoDim_exists hjk (ha_diag j) (ha_diag k) hpos hneg
  obtain ⟨γ, hmax, hγ0⟩ :=
    heteroclinic_global_domain hα_diag hε0 hjk i₀ m₀ hX_max.1 hX_bot hX_top
  have hprops := heteroclinic_scaled_curve_props hα_diag hε0 hjk i₀ m₀ hX_max.1 1
    ⟨isOpen_univ, ordConnected_univ, mem_univ _,
      fun t _ ↦ by simpa using hmax.1.2.2.2 t (mem_univ t)⟩
    hγ0
  have hsuper : ∀ t, superProj (γ t) = X t := fun t ↦ by simpa using (hprops t (mem_univ t)).1
  have hj_eq : ∀ t, γ t (Sum.inr ⟨j, i₀⟩) = 1 := fun t ↦ (hprops t (mem_univ t)).2.1
  let u : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨k, m₀⟩)
  have hu_pos : ∀ t, 0 < u t := fun t ↦ (hprops t (mem_univ t)).2.2.1
  have hu_lt : ∀ t, u t < 1 := fun t ↦ (hprops t (mem_univ t)).2.2.2.1
  have hzero : ∀ t, ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      γ t (Sum.inr ⟨l, m⟩) = 0 := fun t ↦ (hprops t (mem_univ t)).2.2.2.2
  let b : ℝ → ℝ := fun t ↦ subBumpFn ε k (X t)
  have hu_deriv : ∀ t, HasDerivAt u (u t * (1 - u t) * ((1 + u t) * b t - (1 - b t))) t :=
    fun t ↦ (hasDerivAt_hierInr hmax.1 k m₀ (mem_univ t)).congr_deriv (by
      rw [simplexSimplexHeteroclinicVF_inr_single a α ε (hα_diag k m₀)
        (fun m hmk ↦ hzero t k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))), hsuper t])
  have hu_top : Tendsto u atTop (𝓝 1) := by
    have hb_top : Tendsto b atTop (𝓝 1) := by
      have hcont : Continuous (subBumpFn (N := N) ε k) :=
        (subBumpFn_contDiff (m := 1) hε0 k).continuous
      simpa [b, Function.comp_def, subBumpFn_basisVec_self] using
        hcont.continuousAt.tendsto.comp hX_top
    obtain ⟨T, hT⟩ :=
      eventually_atTop.mp (hb_top.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
    exact tendsto_one_of_logistic_growth (c₀ := 1 / 2) (by norm_num) hu_pos hu_lt
      (fun t _ ↦ hu_deriv t)
      (fun t ht ↦ by have hbt := hT t ht; have hut := hu_pos t; nlinarith)
  have hu_bot : Tendsto u atBot (𝓝 1) := by
    have hdist_bot : Tendsto (fun t ↦ ‖X t - basisVec k‖ ^ 2) atBot
        (𝓝 (‖basisVec j - basisVec k‖ ^ 2)) :=
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        hX_bot
    rw [norm_sq_basisVec_sub_basisVec hjk] at hdist_bot
    obtain ⟨T, hT⟩ := eventually_atBot.mp (hdist_bot.eventually (Ioi_mem_nhds hε2))
    have hrev_lim := tendsto_one_of_logistic_growth (u := fun s ↦ u (-s)) (r := fun _ ↦ (1 : ℝ))
      (s₀ := -T) (c₀ := 1) one_pos (fun s ↦ hu_pos (-s)) (fun s ↦ hu_lt (-s))
      (fun s hs ↦ by
        have hs' : -T ≤ s := hs
        have hb0 : b (-s) = 0 := subBumpFn_eq_zero_of_le_sq_norm hε0 k (hT (-s) (by linarith)).le
        refine ((hu_deriv (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
        rw [hb0, smul_eq_mul]; ring)
      (fun _ _ ↦ le_rfl)
    exact (hrev_lim.comp tendsto_neg_atBot_atTop).congr (fun t ↦ by simp)
  let ξ_plus := heteroclinicCorner (basisVec k) j k i₀ m₀ 1
  let ξ_minus := heteroclinicCorner (basisVec j) j k i₀ m₀ 1
  have hγ_top : Tendsto γ atTop (𝓝 ξ_plus) :=
    tendsto_heteroclinicCorner hjk i₀ m₀ hsuper hX_top hj_eq (fun _ ↦ rfl) hu_top hzero
  have hγ_bot : Tendsto γ atBot (𝓝 ξ_minus) :=
    tendsto_heteroclinicCorner hjk i₀ m₀ hsuper hX_bot hj_eq (fun _ ↦ rfl) hu_bot hzero
  have hξ_plus_mem : ξ_plus ∈ extSubNetwork a α ε k := by
    refine mem_extSubNetwork_iff.mpr ⟨superProj_heteroclinicCorner _ _ _ _ _ _, fun l _ m ↦ ?_, ?_⟩
    · simp only [ξ_plus, heteroclinicCorner]; split_ifs <;> simp
    · have hsub : subProj ξ_plus k = basisVec m₀ := by
        ext m; simp [ξ_plus, heteroclinicCorner, hjk.symm]
      rw [hsub]; exact sliceEmbed_basisVec_mem_subNetwork a α ε 1 1 1 k m₀
  have hξ_minus_mem : ξ_minus ∈ extSubNetwork a α ε j := by
    refine mem_extSubNetwork_iff.mpr ⟨superProj_heteroclinicCorner _ _ _ _ _ _, fun l _ m ↦ ?_, ?_⟩
    · simp only [ξ_minus, heteroclinicCorner]; split_ifs <;> simp
    · have hsub : subProj ξ_minus j = basisVec i₀ := by
        ext m; simp [ξ_minus, heteroclinicCorner, hjk]
      rw [hsub]; exact sliceEmbed_basisVec_mem_subNetwork a α ε 1 1 1 j i₀
  refine ⟨univ, γ, hmax, ⟨ξ_minus, ?_⟩, ?_, ⟨ξ_plus, ?_⟩, ?_⟩
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hγ_bot.mapClusterPt
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _)]
    intro z hz; rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    rwa [eq_of_mapClusterPt_of_tendsto' hz hγ_bot]
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hγ_top.mapClusterPt
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _)]
    intro z hz; rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    rwa [eq_of_mapClusterPt_of_tendsto' hz hγ_top]

/-- Corollary of `simplexSimplexHeteroclinicVF_hasHeteroclinicConn` for an oriented digraph `Γ`
and matrix `a` satisfying `IsSimplexCoeff Γ a`: every edge `Γ.Adj j k` (`j ≠ k`) induces a
heteroclinic connection `[extSubNetwork a α ε j → extSubNetwork a α ε k]`. -/
theorem simplexSimplexHeteroclinicVF_hasHeteroclinicConn_of_adj {N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ l, 0 < n l)
    {Γ : Digraph (Fin N)} (hΓ : Γ.IsOriented)
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsSimplexCoeff Γ a)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    {j k : Fin N} (hjk : j ≠ k) (hadj : Γ.Adj j k) :
    HasHeteroclinicConn (simplexSimplexHeteroclinicVF a α ε)
      (extSubNetwork a α ε j) (extSubNetwork a α ε k) :=
  simplexSimplexHeteroclinicVF_hasHeteroclinicConn ha.1 hα_diag hε0 hε2 hjk
    (ha.2.1 j k hjk hadj) (ha.2.2 k j hjk.symm (hΓ hadj)) ⟨0, hn j⟩ ⟨0, hn k⟩

end HeteroclinicConnections

end Papers.arxiv_2603_06157
