module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.Algorithm
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probabilistic Measurability, Block Independence, and $L^2$ Propagation for SSF

Measurability of Algorithm 1 iterates with respect to disjoint `blockSigma` sub-σ-algebras,
conditional/block independence from future and cross-client stochastic gradient seeds, Fubini
zero-mean inner-product identities (`oracle_indep_facts`), and inductive `MemLp _ 2` propagation
across local steps.

## Main declarations

* `roundFamily`, `measurable_roundFamily`, `localPrefixSet`, `omitSet`: joint round noise family
  and causal prefix / leave-one-out index sets.
* `measurable_blockSigma_localProjIterates`, `measurable_blockSigma_localFullIterates`,
  `indepFun_of_blockSigma_not_mem`, `indepFun_localFullIterates_prod_P_noise`: causal measurability
  and independence of local iterates from current and future noise seeds.
* `oracle_indep_facts`: `MemLp _ 2`, conditional variance bound `≤ σ ^ 2`, and Fubini zero-mean
  cross-term identity `∫ ω, ⟪W ω, g (Y ω) (ξ ω) - gradFi (Y ω)⟫ = 0`.
* `memLp_projMat_apply`, `memLp_xProj_apply`, `memLp_transpose_apply`,
  `memLp_one_sub_projMat_apply`, `round_memLp_iterates`: $L^2$ integrability propagation across a
  full SSF round.

## Source correspondence

* `theory.tex` (`sec:theory`): Filtrations `\mathcal{H}_t` (`L196`) and `\mathcal{F}_{t,i,k}`
  (`L432`), used in Lemmas `\label{lemma:client_drift_subspace}`, and
  `\label{lemma:control_variate}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section MeasurabilityAndIndep

/-- Joint round noise family indexed by `Option (Fin N × Fin K)`: `none ↦ P` and
`some (i, k) ↦ ξ i k`. -/
def roundFamily {d r N K : ℕ} {Ω Ωs : Type*}
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (ξ : Fin N → Fin K → Ω → Ωs) :
    Option (Fin N × Fin K) → Ω → Sum (Matrix (Fin r) (Fin d) ℝ) Ωs
  | none, ω => Sum.inl (P ω)
  | some p, ω => Sum.inr (ξ p.1 p.2 ω)

/-- Definitional expansion of `roundFamily`. -/
theorem roundFamily_def {d r N K : ℕ} {Ω Ωs : Type*}
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (ξ : Fin N → Fin K → Ω → Ωs) :
    roundFamily P ξ = fun o ω ↦ match o with
      | none => Sum.inl (P ω)
      | some p => Sum.inr (ξ p.1 p.2 ω) := by
  funext o ω
  cases o <;> rfl

/-- Measurability of `roundFamily` from `Measurable P` and `∀ i k, Measurable (ξ i k)`. -/
theorem measurable_roundFamily {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] {P : Ω → Matrix (Fin r) (Fin d) ℝ}
    {ξ : Fin N → Fin K → Ω → Ωs} (hP : Measurable P) (hξ : ∀ i k, Measurable (ξ i k)) :
    ∀ o, Measurable (roundFamily P ξ o)
  | none => measurable_inl.comp hP
  | some p => measurable_inr.comp (hξ p.1 p.2)

/-- Block of round indices `none` (the projector) and `(i, j)` with `j < k`. -/
def localPrefixSet (N K : ℕ) (i : Fin N) (k : ℕ) : Set (Option (Fin N × Fin K)) :=
  {o | o = none ∨ ∃ p : Fin N × Fin K, o = some p ∧ p.1 = i ∧ p.2.1 < k}

/-- Leave-one-out index set excluding `(i, k)` while keeping `none` and all other `(i', k')`. -/
def omitSet (N K : ℕ) (i : Fin N) (k : Fin K) : Set (Option (Fin N × Fin K)) :=
  {some (i, k)}ᶜ

/-- `localPrefixSet N K i' m ⊆ omitSet N K i k` whenever `i' ≠ i` or `m ≤ k`. -/
theorem localPrefixSet_subset_omitSet {N K : ℕ} {i i' : Fin N} {k : Fin K} {m : ℕ}
    (hdisj : i' ≠ i ∨ m ≤ k.1) :
    localPrefixSet N K i' m ⊆ omitSet N K i k := by
  intro o ho hmem
  rw [Set.mem_singleton_iff] at hmem
  rcases ho with rfl | ⟨p, rfl, hp1, hp2⟩
  · cases hmem
  · cases Option.some.inj hmem
    rcases hdisj with hne | hle
    · exact hne hp1.symm
    · exact Nat.not_le_of_lt hp2 hle

/-- Projector `P` is measurable with respect to any `blockSigma` whose index set contains
`none`. -/
theorem measurable_P_blockSigma {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (ξ : Fin N → Fin K → Ω → Ωs)
    {S : Set (Option (Fin N × Fin K))} (hS : none ∈ S) :
    Measurable[blockSigma (roundFamily P ξ) S] P := by
  have hZ0 : Measurable[blockSigma (roundFamily P ξ) S] (roundFamily P ξ none) :=
    measurable_blockSigma_of_mem hS
  have hfun : P = fun ω ↦ Sum.elim id (fun _ ↦ (0 : Matrix (Fin r) (Fin d) ℝ))
      (roundFamily P ξ none ω) := rfl
  rw [hfun]
  exact (Measurable.sumElim measurable_id measurable_const).comp hZ0

/-- Noise seed `ξ i k` is measurable with respect to any `blockSigma` whose index set contains
`some (i, k)`. -/
theorem measurable_xi_blockSigma {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (ξ : Fin N → Fin K → Ω → Ωs)
    {S : Set (Option (Fin N × Fin K))} {i : Fin N} {k : Fin K} (hS : some (i, k) ∈ S) :
    Measurable[blockSigma (roundFamily P ξ) S] (ξ i k) := by
  rcases isEmpty_or_nonempty Ω with hE | ⟨⟨ω₀⟩⟩
  · have : IsEmpty Ω := hE
    intro s _
    simp [Set.eq_empty_of_isEmpty]
  · have hZk : Measurable[blockSigma (roundFamily P ξ) S] (roundFamily P ξ (some (i, k))) :=
      measurable_blockSigma_of_mem hS
    have hfun : ξ i k = fun ω ↦ Sum.elim (fun _ ↦ ξ i k ω₀) id
        (roundFamily P ξ (some (i, k)) ω) := rfl
    rw [hfun]
    exact (Measurable.sumElim measurable_const measurable_id).comp hZk

private lemma measurable_toEuclideanLin_apply {m n : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable[mS] A)
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (A ω).toEuclideanLin (f ω)) := by
  have hfun : (fun ω ↦ (A ω).toEuclideanLin (f ω)) =
      WithLp.toLp 2 ∘ (fun ω i ↦ ∑ j : Fin n, A ω i j * (f ω).ofLp j) := by
    ext ω i
    rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hAij : Measurable[mS] (fun ω ↦ A ω i j) := by
    have hM : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
      change Measurable (fun M : Fin m → Fin n → ℝ ↦ M i j)
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact hM.comp hA
  have hfj : Measurable[mS] (fun ω ↦ (f ω).ofLp j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hf
  exact hAij.mul hfj

private lemma measurable_transpose_apply_fun {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {f : Ω → EuclideanSpace ℝ (Fin r)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (P ω)ᵀ.toEuclideanLin (f ω)) := by
  refine measurable_toEuclideanLin_apply ?_ hf
  change Measurable[mS] (fun ω (j : Fin d) (i : Fin r) ↦ P ω i j)
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun i ↦ ?_
  have hM : Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ M i j) := by
    change Measurable (fun M : Fin r → Fin d → ℝ ↦ M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hM.comp hP

private lemma measurable_xProj_apply {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ xProj M x) := by
  have hfun : (fun M : Matrix (Fin r) (Fin d) ℝ ↦ xProj M x) =
      fun M ↦ M.toEuclideanLin x := funext fun M ↦ xProj_def M x
  rw [hfun]
  exact (continuous_matrix_toEuclideanLin_apply x).measurable

private lemma measurable_xRes_apply {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ xRes M x) :=
  (continuous_xRes_apply x).measurable

private lemma measurable_localProjIterates_step {d r N K : ℕ} {Ω Ωs : Type*}
    [mS : MeasurableSpace Ω] [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hgi : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) {k : ℕ} (hk : k < K)
    (hPm : Measurable[mS] P)
    (hy : Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k))
    (hξk : Measurable[mS] (ξ i ⟨k, hk⟩)) :
    Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i (k + 1)) := by
  have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i (k + 1)) =
      fun ω ↦
        localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
          ηl • (xProj (P ω) (g i
            ((P ω)ᵀ.toEuclideanLin
              (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) +
                xRes (P ω) x)
            (ξ i ⟨k, hk⟩ ω)) - xProj (P ω) (cClient i) + xProj (P ω) cGlob) :=
    funext fun ω ↦ localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ hk
  rw [hcongr]
  have hT := measurable_transpose_apply_fun hPm hy
  have hxRes_m : Measurable (fun ω ↦ xRes (P ω) x) := (measurable_xRes_apply x).comp hPm
  have hyk := hT.add hxRes_m
  have hg_m := (hgi i).measurable.comp (hyk.prodMk hξk)
  have hproj_g : Measurable (fun ω ↦ xProj (P ω) (g i ((P ω)ᵀ.toEuclideanLin
      (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x)
      (ξ i ⟨k, hk⟩ ω))) := by
    simp only [xProj_def]
    exact measurable_toEuclideanLin_apply hPm hg_m
  have hc1 := (measurable_xProj_apply (cClient i)).comp hPm
  have hc2 := (measurable_xProj_apply cGlob).comp hPm
  exact hy.sub (((hproj_g.sub hc1).add hc2).const_smul ηl)

private lemma measurable_localFullIterates_aux {d r N K : ℕ} {Ω Ωs : Type*}
    [mS : MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) (k : ℕ)
    (hPm : Measurable[mS] P)
    (hy : Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) :
    Measurable[mS]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
  have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x :=
    funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
  rw [hfun]
  exact (measurable_transpose_apply_fun hPm hy).add ((measurable_xRes_apply x).comp hPm)

/-- `localProjIterates` up to step `k` is measurable with respect to `blockSigma` on
`localPrefixSet N K i k`. -/
theorem measurable_blockSigma_localProjIterates {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) (k : ℕ) :
    Measurable[blockSigma (roundFamily P ξ) (localPrefixSet N K i k)]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
  let Z := roundFamily P ξ
  have hP_m : ∀ m, Measurable[blockSigma Z (localPrefixSet N K i m)] P := fun m ↦
    measurable_P_blockSigma P ξ (Or.inl rfl)
  induction k with
  | zero =>
    have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
        fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
    rw [h0]
    exact (measurable_xProj_apply x).comp (hP_m 0)
  | succ k ih =>
    have hmono : blockSigma Z (localPrefixSet N K i k) ≤
        blockSigma Z (localPrefixSet N K i (k + 1)) :=
      blockSigma_mono fun o ho ↦ by
        rcases ho with rfl | ⟨p, rfl, hp1, hp2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨p, rfl, hp1, Nat.lt_succ_of_lt hp2⟩
    have ih' := ih.mono hmono le_rfl
    by_cases hk : k < K
    · exact measurable_localProjIterates_step (mS := blockSigma Z (localPrefixSet N K i (k + 1)))
        hg ηl P x cClient cGlob ξ i hk (hP_m (k + 1)) ih'
        (measurable_xi_blockSigma P ξ (Or.inr ⟨(i, ⟨k, hk⟩), rfl, rfl, Nat.lt_succ_self k⟩))
    · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i (k + 1)) =
          fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
        funext fun ω ↦ localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hk
      rw [hcongr]
      exact ih'

/-- `localFullIterates` up to step `k` is measurable with respect to `blockSigma` on
`localPrefixSet N K i k`. -/
theorem measurable_blockSigma_localFullIterates {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) (k : ℕ) :
    Measurable[blockSigma (roundFamily P ξ) (localPrefixSet N K i k)]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) :=
  measurable_localFullIterates_aux (mS := blockSigma (roundFamily P ξ) (localPrefixSet N K i k))
    g ηl P x cClient cGlob ξ i k (measurable_P_blockSigma P ξ (Or.inl rfl))
    (measurable_blockSigma_localProjIterates hg ηl P x cClient cGlob ξ i k)

/-- Any `W` measurable with respect to `blockSigma (roundFamily P ξ) S` with `some (i, k) ∉ S` is
independent of `ξ i k`. -/
theorem indepFun_of_blockSigma_not_mem {d r N K : ℕ} {Ω Ωs β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace β] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {ξ : Fin N → Fin K → Ω → Ωs}
    (hP_m : Measurable P) (hξ_m : ∀ a b, Measurable (ξ a b))
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    {S : Set (Option (Fin N × Fin K))} {i : Fin N} {k : Fin K} (hnot : some (i, k) ∉ S)
    {W : Ω → β} (hW : Measurable[blockSigma (roundFamily P ξ) S] W) :
    IndepFun W (ξ i k) prob := by
  rcases isEmpty_or_nonempty Ω with hE | _
  · have : IsEmpty Ω := hE
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    simp [Set.eq_empty_of_isEmpty]
  let Z := roundFamily P ξ
  let T : Set (Option (Fin N × Fin K)) := {some (i, k)}
  have hST : Disjoint S T := Set.disjoint_singleton_right.2 hnot
  have hZ_indep : iIndepFun (fun o : ↥(S ∪ T) ↦ Z o.1) prob :=
    hIndep.precomp Subtype.val_injective
  have hZ_m : ∀ o ∈ S ∪ T, Measurable (Z o) := fun o _ ↦ measurable_roundFamily hP_m hξ_m o
  have hξ_block : Measurable[blockSigma Z T] (ξ i k) :=
    measurable_xi_blockSigma P ξ rfl
  exact indepFun_of_measurable_blockSigma hZ_indep hZ_m hST hW hξ_block

/-- Joint independence of `(localFullIterates ... i k, P)` and `ξ i' k'` whenever `i' ≠ i`
or `k ≤ k'`. -/
theorem indepFun_localFullIterates_prod_P_noise {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) {P : Ω → Matrix (Fin r) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hP_m : Measurable P) (hξ_m : ∀ a b, Measurable (ξ a b))
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i i' : Fin N) (k : ℕ) (k' : Fin K) (hdisj : i' ≠ i ∨ k ≤ k'.1) :
    IndepFun
      (fun ω ↦ (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k, P ω))
      (ξ i' k') prob := by
  have hy := measurable_blockSigma_localFullIterates hg ηl P x cClient cGlob ξ i k
  have hP_block : Measurable[blockSigma (roundFamily P ξ) (localPrefixSet N K i k)] P :=
    measurable_P_blockSigma P ξ (Or.inl rfl)
  have hnot : some (i', k') ∉ localPrefixSet N K i k := by
    intro hmem
    exact localPrefixSet_subset_omitSet (Or.imp Ne.symm id hdisj) hmem (Set.mem_singleton _)
  exact indepFun_of_blockSigma_not_mem hP_m hξ_m hIndep hnot (hy.prodMk hP_block)

/-- Ambient measurability of `localProjIterates`, `localFullIterates`, and `localGrad`. -/
theorem measurable_round_quantities {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) {P : Ω → Matrix (Fin r) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hP_m : Measurable P) (hξ_m : ∀ a b, Measurable (ξ a b)) :
    (∀ i k, Measurable
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) ∧
    (∀ i k, Measurable
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) ∧
    (∀ i k, Measurable
      (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) := by
  have hle : ∀ S, blockSigma (roundFamily P ξ) S ≤ (inferInstance : MeasurableSpace Ω) :=
    fun S ↦ blockSigma_le _ fun o _ ↦ measurable_roundFamily hP_m hξ_m o
  have hProj : ∀ i k, Measurable
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) :=
    fun i k ↦ (measurable_blockSigma_localProjIterates hg ηl P x cClient cGlob ξ i k).mono
      (hle _) le_rfl
  have hFull : ∀ i k, Measurable
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) :=
    fun i k ↦ (measurable_blockSigma_localFullIterates hg ηl P x cClient cGlob ξ i k).mono
      (hle _) le_rfl
  have hGrad : ∀ i k, Measurable
      (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := fun i k ↦ by
    have hfun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) :=
      funext fun ω ↦ localGrad_def _ _ _ _ _ _ _ _ _
    rw [hfun]
    exact (hg i).measurable.comp ((hFull i k.1).prodMk (hξ_m i k))
  exact ⟨hProj, hFull, hGrad⟩

end MeasurabilityAndIndep

section OracleAndMemLp

private lemma aestronglyMeasurable_toEuclideanLin_apply {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {prob : Measure Ω}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : AEStronglyMeasurable f prob) :
    AEStronglyMeasurable (fun ω ↦ (A ω).toEuclideanLin (f ω)) prob := by
  have hfun : (fun ω ↦ (A ω).toEuclideanLin (f ω)) =
      fun ω ↦ ∑ i : Fin m, (∑ j : Fin n, A ω i j * (f ω).ofLp j) •
        WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
    ext ω k
    have h1 : ((A ω).toEuclideanLin (f ω)).ofLp k = ∑ j : Fin n, A ω k j * (f ω).ofLp j := rfl
    rw [h1]
    have hsum_ofLp : ∀ (s : Finset (Fin m)) (g : Fin m → EuclideanSpace ℝ (Fin m)),
        (∑ i ∈ s, g i).ofLp k = ∑ i ∈ s, (g i).ofLp k := by
      classical
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_ofLp]
    simp
  rw [hfun]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_).smul_const _
  have hAij : Measurable (fun ω ↦ A ω i j) := by
    have hM : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
      change Measurable (fun M : Fin m → Fin n → ℝ ↦ M i j)
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact hM.comp hA
  have hfj : AEStronglyMeasurable (fun ω ↦ (f ω).ofLp j) prob :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).comp_aestronglyMeasurable hf
  exact hAij.aestronglyMeasurable.mul hfj

private lemma measurable_projMat_fn {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable P) :
    Measurable (fun ω ↦ projMat (P ω)) := by
  have hfun : (fun ω ↦ projMat (P ω)) =
      fun ω i j ↦ ∑ k : Fin r, P ω k i * P ω k j := by
    ext ω i j
    simp [projMat_def, Matrix.mul_apply]
  rw [hfun]
  change Measurable (fun ω ↦ fun i j ↦ ∑ k : Fin r, P ω k i * P ω k j)
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hPkc : ∀ k c, Measurable (fun ω ↦ P ω k c) := fun k c ↦ by
    have hM : Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ M k c) := by
      change Measurable (fun M : Fin r → Fin d → ℝ ↦ M k c)
      exact (measurable_pi_apply c).comp (measurable_pi_apply k)
    exact hM.comp hP
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hPkc k i).mul (hPkc k j)

private lemma measurable_transpose_fn {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable P) :
    Measurable (fun ω ↦ (P ω)ᵀ) := by
  change Measurable (fun ω (j : Fin d) (i : Fin r) ↦ P ω i j)
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
  have hM : Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ M i j) := by
    change Measurable (fun M : Fin r → Fin d → ℝ ↦ M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hM.comp hP

/-- `MemLp _ 2` preservation under `projMat (P ω)` for orthonormal-row `P`. -/
theorem memLp_projMat_apply {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 prob) :
    MemLp (fun ω ↦ (projMat (P ω)).toEuclideanLin (f ω)) 2 prob :=
  hf.norm.mono' (aestronglyMeasurable_toEuclideanLin_apply (measurable_projMat_fn hP_m)
    hf.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_projMat_le (hP_orth ω) (f ω))

/-- `MemLp _ 2` preservation under `(1 - projMat (P ω))` for orthonormal-row `P`. -/
theorem memLp_one_sub_projMat_apply {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 prob) :
    MemLp (fun ω ↦ (1 - projMat (P ω)).toEuclideanLin (f ω)) 2 prob := by
  have hfun : (fun ω ↦ (1 - projMat (P ω)).toEuclideanLin (f ω)) =
      fun ω ↦ f ω - (projMat (P ω)).toEuclideanLin (f ω) := funext fun ω ↦ by
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin]
  rw [hfun]
  exact hf.sub (memLp_projMat_apply hP_m hP_orth hf)

/-- `MemLp _ 2` preservation under `xProj (P ω)` for orthonormal-row `P`. -/
theorem memLp_xProj_apply {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 prob) :
    MemLp (fun ω ↦ xProj (P ω) (f ω)) 2 prob := by
  have hfun : (fun ω ↦ xProj (P ω) (f ω)) = fun ω ↦ (P ω).toEuclideanLin (f ω) :=
    funext fun ω ↦ xProj_def _ _
  rw [hfun]
  exact hf.norm.mono' (aestronglyMeasurable_toEuclideanLin_apply hP_m hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa only [xProj_def, Real.norm_of_nonneg (norm_nonneg _)] using
        norm_xProj_le (hP_orth ω) (f ω))

/-- `MemLp _ 2` preservation under `(P ω)ᵀ.toEuclideanLin` for orthonormal-row `P`. -/
theorem memLp_transpose_apply {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {f : Ω → EuclideanSpace ℝ (Fin r)} (hf : MemLp f 2 prob) :
    MemLp (fun ω ↦ (P ω)ᵀ.toEuclideanLin (f ω)) 2 prob :=
  hf.norm.mono' (aestronglyMeasurable_toEuclideanLin_apply (measurable_transpose_fn hP_m)
    hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using
        (norm_transpose_toEuclideanLin (hP_orth ω) (f ω)).le)

/-- Generalized `oracle_indep_facts`: when `(W, Y)` is independent of `ξ` with `prob.map ξ = μ`,
we get `MemLp _ 2` of `g(Y, ξ)` and noise, conditional variance `≤ σ^2`, and
`∫ ω, ⟪W ω, g(Y ω, ξ ω) - gradFi(Y ω)⟫ = 0`. -/
theorem oracle_indep_facts {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {W Y : Ω → EuclideanSpace ℝ (Fin d)} {ξ : Ω → Ωs}
    (hW : Measurable W) (hWL2 : MemLp W 2 prob)
    (hY : Measurable Y) (hYL2 : MemLp Y 2 prob)
    (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun (fun ω ↦ (W ω, Y ω)) ξ prob) :
    MemLp (fun ω ↦ g (Y ω) (ξ ω)) 2 prob ∧
      MemLp (fun ω ↦ g (Y ω) (ξ ω) - gradFi (Y ω)) 2 prob ∧
      ∫ ω, ‖g (Y ω) (ξ ω) - gradFi (Y ω)‖ ^ 2 ∂prob ≤ σ ^ 2 ∧
      ∫ ω, ⟪W ω, g (Y ω) (ξ ω) - gradFi (Y ω)⟫ ∂prob = 0 := by
  rw [isStochasticGradOracle_iff] at hg
  obtain ⟨_, hg_sm, hg_L2, hg_mean, hg_var⟩ := hg
  obtain ⟨L, hL⟩ := hgrad_lip
  have hgrad_cont : Continuous gradFi := by
    have hlip : LipschitzWith (Real.toNNReal (max L 0)) gradFi :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
        exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    exact hlip.continuous
  have hgrad_L2 : MemLp (fun ω ↦ gradFi (Y ω)) 2 prob := by
    have hbd : MemLp (fun ω ↦ ‖gradFi 0‖ + max L 0 * ‖Y ω‖) 2 prob :=
      (memLp_const ‖gradFi 0‖).add (hYL2.norm.const_mul (max L 0))
    refine hbd.mono' (hgrad_cont.comp_aestronglyMeasurable hYL2.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have h0 := (hL (Y ω) 0).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    rw [sub_zero] at h0
    have htri : ‖gradFi (Y ω)‖ ≤ ‖gradFi (Y ω) - gradFi 0‖ + ‖gradFi 0‖ := by
      calc ‖gradFi (Y ω)‖ = ‖(gradFi (Y ω) - gradFi 0) + gradFi 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖gradFi (Y ω) - gradFi 0‖ + ‖gradFi 0‖ := norm_add_le _ _
    linarith
  have hYξ_indep : IndepFun Y ξ prob := hIndep.comp measurable_snd measurable_id
  have hprod_meas : Measurable (fun ω ↦ (Y ω, ξ ω)) := hY.prodMk hξ
  have hmap_eq : prob.map (fun ω ↦ (Y ω, ξ ω)) = (prob.map Y).prod μ := by
    rw [← hξ_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hξ.aemeasurable).1 hYξ_indep
  let noise : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d) :=
    fun y s ↦ g y s - gradFi y
  have hnoise_sm : StronglyMeasurable (Function.uncurry noise) :=
    hg_sm.sub (hgrad_cont.stronglyMeasurable.comp_measurable measurable_fst)
  have hnoise_sq_sm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ωs ↦
      ‖noise p.1 p.2‖ ^ 2) := hnoise_sm.norm.pow 2
  have hprob_Y : IsProbabilityMeasure (prob.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hnoise_sq_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ωs ↦ ‖noise p.1 p.2‖ ^ 2)
      ((prob.map Y).prod μ) := by
    refine (integrable_prod_iff hnoise_sq_sm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun y ↦ ?_
      exact ((hg_L2 y).sub (memLp_const (gradFi y))).integrable_norm_pow (by norm_num)
    · have hnorm_sm : StronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∫ u, ‖‖noise y u‖ ^ 2‖ ∂μ) := hnoise_sq_sm.norm.integral_prod_right'
      refine (integrable_const (σ ^ 2)).mono' hnorm_sm.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcongr : (fun u ↦ ‖‖noise y u‖ ^ 2‖) = fun u ↦ ‖noise y u‖ ^ 2 :=
        funext fun u ↦ Real.norm_of_nonneg (sq_nonneg _)
      rw [hcongr]
      exact hg_var y
  have hnoise_sq_int : Integrable (fun ω ↦ ‖noise (Y ω) (ξ ω)‖ ^ 2) prob :=
    (integrable_map_measure hnoise_sq_sm.aestronglyMeasurable hprod_meas.aemeasurable).1
      (hmap_eq ▸ hnoise_sq_prod)
  have hnoise_L2 : MemLp (fun ω ↦ noise (Y ω) (ξ ω)) 2 prob :=
    (memLp_two_iff_integrable_sq_norm
      (hnoise_sm.comp_measurable hprod_meas).aestronglyMeasurable).2 hnoise_sq_int
  have hg_comp_L2 : MemLp (fun ω ↦ g (Y ω) (ξ ω)) 2 prob := by
    have hfun : (fun ω ↦ g (Y ω) (ξ ω)) = fun ω ↦ noise (Y ω) (ξ ω) + gradFi (Y ω) := by
      ext ω; simp [noise]
    rw [hfun]
    exact hnoise_L2.add hgrad_L2
  have hvar_le : ∫ ω, ‖noise (Y ω) (ξ ω)‖ ^ 2 ∂prob ≤ σ ^ 2 := by
    calc ∫ ω, ‖noise (Y ω) (ξ ω)‖ ^ 2 ∂prob
        = ∫ p : EuclideanSpace ℝ (Fin d) × Ωs, ‖noise p.1 p.2‖ ^ 2
            ∂(prob.map (fun ω ↦ (Y ω, ξ ω))) := by
          rw [integral_map hprod_meas.aemeasurable hnoise_sq_sm.aestronglyMeasurable]
      _ = ∫ p : EuclideanSpace ℝ (Fin d) × Ωs, ‖noise p.1 p.2‖ ^ 2
            ∂((prob.map Y).prod μ) := by rw [hmap_eq]
      _ = ∫ y : EuclideanSpace ℝ (Fin d), (∫ u : Ωs, ‖noise y u‖ ^ 2 ∂μ) ∂(prob.map Y) :=
          integral_prod _ hnoise_sq_prod
      _ ≤ ∫ _y : EuclideanSpace ℝ (Fin d), σ ^ 2 ∂(prob.map Y) := by
          have h_sm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
              ∫ u : Ωs, ‖noise y u‖ ^ 2 ∂μ) (prob.map Y) :=
            hnoise_sq_sm.integral_prod_right'.aestronglyMeasurable
          refine integral_mono ((integrable_const (σ ^ 2)).mono' h_sm ?_) (integrable_const _) ?_
          · exact Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
              exact hg_var y
          · exact fun y ↦ hg_var y
      _ = σ ^ 2 := by simp [integral_const, probReal_univ]
  refine ⟨hg_comp_L2, hnoise_L2, hvar_le, ?_⟩
  have hWY_meas : Measurable (fun ω ↦ (W ω, Y ω)) := hW.prodMk hY
  have hprod3_meas : Measurable (fun ω ↦ ((W ω, Y ω), ξ ω)) := hWY_meas.prodMk hξ
  have hmap3 : prob.map (fun ω ↦ ((W ω, Y ω), ξ ω)) =
      (prob.map (fun ω ↦ (W ω, Y ω))).prod μ := by
    rw [← hξ_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hWY_meas.aemeasurable hξ.aemeasurable).1 hIndep
  have hW_int : Integrable (fun ω ↦ ⟪W ω, noise (Y ω) (ξ ω)⟫) prob := by
    have hsm : AEStronglyMeasurable (fun ω ↦ ⟪W ω, noise (Y ω) (ξ ω)⟫) prob :=
      (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
        (hWL2.aestronglyMeasurable.prodMk hnoise_L2.aestronglyMeasurable)
    have hdom : Integrable (fun ω ↦ ‖W ω‖ * ‖noise (Y ω) (ξ ω)‖) prob :=
      hWL2.norm.integrable_mul hnoise_L2.norm
    exact hdom.mono' hsm (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (W ω) (noise (Y ω) (ξ ω)))
  have hinner_sm : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs ↦
        ⟪q.1.1, noise q.1.2 q.2⟫) := by
    have h1 : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs ↦ q.1.1) :=
      measurable_fst.fst.stronglyMeasurable
    have h2 : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs ↦ noise q.1.2 q.2) :=
      hnoise_sm.comp_measurable (measurable_fst.snd.prodMk measurable_snd)
    have hpair : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs ↦
          (q.1.1, noise q.1.2 q.2)) := h1.prodMk h2
    exact (continuous_fst.inner continuous_snd).comp_stronglyMeasurable hpair
  have hinner_prod : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs ↦
        ⟪q.1.1, noise q.1.2 q.2⟫) ((prob.map (fun ω ↦ (W ω, Y ω))).prod μ) := by
    rw [← hmap3]
    exact (integrable_map_measure hinner_sm.aestronglyMeasurable hprod3_meas.aemeasurable).2 hW_int
  calc ∫ ω, ⟪W ω, noise (Y ω) (ξ ω)⟫ ∂prob
      = ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ωs,
          ⟪q.1.1, noise q.1.2 q.2⟫ ∂(prob.map (fun ω ↦ ((W ω, Y ω), ξ ω))) := by
        rw [integral_map hprod3_meas.aemeasurable hinner_sm.aestronglyMeasurable]
    _ = ∫ q, ⟪q.1.1, noise q.1.2 q.2⟫ ∂((prob.map (fun ω ↦ (W ω, Y ω))).prod μ) := by rw [hmap3]
    _ = ∫ z, (∫ u, ⟪z.1, noise z.2 u⟫ ∂μ) ∂(prob.map (fun ω ↦ (W ω, Y ω))) :=
        integral_prod _ hinner_prod
    _ = ∫ _z, (0 : ℝ) ∂(prob.map (fun ω ↦ (W ω, Y ω))) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        have hnz_int : Integrable (noise z.2) μ :=
          ((hg_L2 z.2).sub (memLp_const (gradFi z.2))).integrable one_le_two
        have hnz_mean : ∫ u, noise z.2 u ∂μ = 0 := by
          simp only [noise, integral_sub ((hg_L2 z.2).integrable one_le_two) (integrable_const _),
            hg_mean z.2, integral_const, probReal_univ, one_smul, sub_self]
        rw [integral_inner hnz_int z.1, hnz_mean, inner_zero_right]
    _ = 0 := integral_zero _ _

/-- Inductive `MemLp _ 2` propagation for `localProjIterates`, `localFullIterates`,
`localGrad`, and `localNoise` across all local steps. -/
theorem round_memLp_iterates {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (∀ i k, MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) ∧
      (∀ i k, MemLp (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob) := by
  have hg_sm : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)) :=
    fun i ↦ (hA2 i).stronglyMeasurable
  have hA1' : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (F i) (gradF i) :=
    hasClientLipschitzGrad_iff.1 hA1
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP.measurable hξ_m
  have hProj_L2 : ∀ i k, MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob := by
    intro i k
    induction k with
    | zero =>
      have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
          fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
      rw [h0]
      exact memLp_xProj_apply hP.measurable hP.isOrthonormalCols (memLp_const x)
    | succ k ih =>
      by_cases hk : k < K
      · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (k + 1)) =
            fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
              ηl • (xProj (P ω) (localGrad g ηl (P ω) x cClient cGlob
                (fun a b ↦ ξ a b ω) i ⟨k, hk⟩) - xProj (P ω) (cClient i) +
                xProj (P ω) cGlob) := funext fun ω ↦ by
          simpa [localGrad_def, localFullIterates_def] using
            localProjIterates_succ_of_lt g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i hk
        rw [hcongr]
        have hFullk : MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i k) 2 prob := by
          have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k) =
              fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
                (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x :=
            funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
          rw [hfun]
          refine (memLp_transpose_apply hP.measurable hP.isOrthonormalCols ih).add ?_
          have hres : (fun ω ↦ xRes (P ω) x) = fun ω ↦ x - (projMat (P ω)).toEuclideanLin x :=
            funext fun ω ↦ by rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply,
              one_toEuclideanLin]
          rw [hres]
          exact (memLp_const x).sub
            (memLp_projMat_apply hP.measurable hP.isOrthonormalCols (memLp_const x))
        have hYk_ind : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)),
            localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k))
            (ξ i ⟨k, hk⟩) prob := by
          have hind := indepFun_localFullIterates_prod_P_noise hg_sm ηl x cClient cGlob
            hP.measurable hξ_m hIndep i i k ⟨k, hk⟩ (Or.inr le_rfl)
          exact hind.comp (measurable_const.prodMk measurable_fst) measurable_id
        have hOrac := oracle_indep_facts (hA2 i) ⟨L, (hA1' i).lipschitz⟩
          measurable_const (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d)))
          (hm.2.1 i k) hFullk (hξ_m i ⟨k, hk⟩) (hξ_map i ⟨k, hk⟩) hYk_ind
        have hg_L2 : MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i ⟨k, hk⟩) 2 prob := by
          have hfun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i ⟨k, hk⟩) =
              fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
                (fun a b ↦ ξ a b ω) i k) (ξ i ⟨k, hk⟩ ω) :=
            funext fun ω ↦ localGrad_def _ _ _ _ _ _ _ _ _
          rw [hfun]
          exact hOrac.1
        have hp1 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols hg_L2
        have hc1 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols
          (memLp_const (μ := prob) (cClient i))
        have hc2 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols
          (memLp_const (μ := prob) cGlob)
        exact ih.sub (((hp1.sub hc1).add hc2).const_smul ηl)
      · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (k + 1)) =
            fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
          funext fun ω ↦ localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hk
        rw [hcongr]
        exact ih
  have hFull_L2 : ∀ i k, MemLp (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k) 2 prob := fun i k ↦ by
    have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x :=
      funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
    rw [hfun]
    refine (memLp_transpose_apply hP.measurable hP.isOrthonormalCols (hProj_L2 i k)).add ?_
    have hres : (fun ω ↦ xRes (P ω) x) = fun ω ↦ x - (projMat (P ω)).toEuclideanLin x :=
      funext fun ω ↦ by rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply,
        one_toEuclideanLin]
    rw [hres]
    exact (memLp_const x).sub
      (memLp_projMat_apply hP.measurable hP.isOrthonormalCols (memLp_const x))
  have hGrad_Noise : ∀ i (k : Fin K),
      MemLp (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) 2 prob ∧
      MemLp (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) 2 prob := fun i k ↦ by
    have hYk_ind : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)),
        localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1))
        (ξ i k) prob := by
      have hind := indepFun_localFullIterates_prod_P_noise hg_sm ηl x cClient cGlob
        hP.measurable hξ_m hIndep i i k.1 k (Or.inr le_rfl)
      exact hind.comp (measurable_const.prodMk measurable_fst) measurable_id
    have hOrac := oracle_indep_facts (hA2 i) ⟨L, (hA1' i).lipschitz⟩
      measurable_const (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d)))
      (hm.2.1 i k.1) (hFull_L2 i k.1) (hξ_m i k) (hξ_map i k) hYk_ind
    have hg_fun : (fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) :=
      funext fun ω ↦ localGrad_def _ _ _ _ _ _ _ _ _
    have hn_fun : (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) -
          gradF i (localFullIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i k.1) :=
      funext fun ω ↦ by rw [localNoise_def, localGrad_def]
    rw [hg_fun, hn_fun]
    exact ⟨hOrac.1, hOrac.2.1⟩
  exact ⟨hProj_L2, hFull_L2, fun i k ↦ (hGrad_Noise i k).1, fun i k ↦ (hGrad_Noise i k).2⟩

end OracleAndMemLp

end Papers.arxiv_2604_25467

end
