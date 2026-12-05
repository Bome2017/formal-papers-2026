module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27160.Weights

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Sum Operator and Its Inverse

Formalization of Section 2.3 of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`),
developing $\mathcal{S}_{d,C}$, $T^\uparrow_{d,C}$, $T^\downarrow_{d,C}$, finite-dimensional
bijectivity onto $\mathcal{M}_d$, and $\mathcal{P}_\infty \subsetneq \mathcal{A}_\infty
\subsetneq \mathcal{N}_\infty \subsetneq \mathcal{M}_\infty$.

## Main declarations

* `Papers.arxiv_2604_27160.IsSummableWeight`, `Papers.arxiv_2604_27160.sumOp`,
  `Papers.arxiv_2604_27160.invSumOp`: summable weights $\mathcal{S}_{d,C}$, the sum operator
  $T^\uparrow_{d,C}$, and its inverse $T^\downarrow_{d,C}$ on $\mathcal{M}_d$.
* `Papers.arxiv_2604_27160.range_sumOp_eq_range_sumOp_one`,
  `Papers.arxiv_2604_27160.diffOp_sumOp`,
  `Papers.arxiv_2604_27160.isNullCompletelyMonotone_sumOp`: scaling invariance, iterated
  difference formula, and $T^\uparrow_{d,C}(\mathcal{S}_{d,C}) \subseteq \mathcal{N}_d$.
* `Papers.arxiv_2604_27160.antitone_diffOp_sdiff_prefixSet`,
  `Papers.arxiv_2604_27160.diffOp_sdiff_prefixSet_mem_Icc`,
  `Papers.arxiv_2604_27160.tendsto_diffOp_sdiff_prefixSet`,
  `Papers.arxiv_2604_27160.diffOp_prefixSet_sdiff_eq_sum`,
  `Papers.arxiv_2604_27160.invSumOp_fin_eq_sum`,
  `Papers.arxiv_2604_27160.invSumOp_inf_tendsto`: convergence and alternating-sum
  representations for $T^\downarrow_{d,C}$.
* `Papers.arxiv_2604_27160.sum_alternating_double_prefixSet`,
  `Papers.arxiv_2604_27160.invSumOp_sumOp_fin`,
  `Papers.arxiv_2604_27160.sumOp_invSumOp_fin`,
  `Papers.arxiv_2604_27160.sumOp_bijOn_fin`, `Papers.arxiv_2604_27160.sumOp_invOn_fin`:
  double-sum cancellation and finite-dimensional bijectivity.
* `Papers.arxiv_2604_27160.IsFiniteSumCM`, `Papers.arxiv_2604_27160.IsSigmaContCM`,
  `Papers.arxiv_2604_27160.invSumOp_isSummableWeight_and_sumOp_invSumOp_inf`,
  `Papers.arxiv_2604_27160.isSigmaContCM_iff_sumOp_invSumOp`,
  `Papers.arxiv_2604_27160.invSumOp_sumOp_inf`,
  `Papers.arxiv_2604_27160.isSigmaContCM_subset_range_sumOp`,
  `Papers.arxiv_2604_27160.range_sumOp_ssubset_nullCM_ssubset_cm`,
  `Papers.arxiv_2604_27160.isFiniteSumCM_ssubset_range_sumOp`,
  `Papers.arxiv_2604_27160.sumOp_bijOn_inf`, `Papers.arxiv_2604_27160.invSumOp_range_inf`,
  `Papers.arxiv_2604_27160.sumOp_invSumOp_le_inf`,
  `Papers.arxiv_2604_27160.sumOp_invSumOp_eq_iff_inf`,
  `Papers.arxiv_2604_27160.isFiniteSumCM_ssubset_isSigmaContCM`: infinite-dimensional range
  $\mathcal{A}_\infty$ and strict inclusions.
* `Papers.arxiv_2604_27160.isSummableWeight_rpow_of_summable_sumOp`,
  `Papers.arxiv_2604_27160.summable_sumOp_rpow_of_isSummableWeight`: power-summability
  transfer lemmas.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`),
Section 2.3 (`\label{Subsec:Sum_Op_Inv}`, lines 667–1253):
* $\mathcal{S}_{d,C}$, $T^\uparrow_{d,C}$ (lines 670–685), `\eqref{eq:C_OBdA_1}` (line 695),
  `\eqref{rep_dif_of_dif_gamma_up}` & Lemma `\ref{cmd:claim_iii_neu}` (lines 700–749).
* Remark `\ref{r1}` (lines 751–756), $T^\downarrow_{d,C}$ (lines 758–774), Lemma
  `\ref{cmd:claim_ii_neu}` (`\eqref{g7}`, `\eqref{g2}`, `\eqref{g3}`, lines 776–804).
* Lemma `\ref{Lem:auxiliary_fact}` (lines 808–850) and Theorem `\ref{t1a}` (lines 859–914).
* $\mathcal{P}_\infty$, $\mathcal{A}_\infty$ (`\eqref{def_A_d}`, lines 918–930), Theorem
  `\ref{t1b}` (lines 932–1193) via Lemmas `\ref{l31}`, `\ref{l30}`, `\ref{l32}`, `\ref{l35}`,
  `\ref{l36}`, and `\eqref{eq:repAd}`.
* Lemma `\ref{l3}` (lines 1208–1253): `isSummableWeight_rpow_of_summable_sumOp`,
  `summable_sumOp_rpow_of_isSummableWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_27160

/-! ### Summable Weights -/

private lemma even_pow_nonneg (C : ℝ) (k : ℕ) : 0 ≤ C ^ (2 * k) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg C) k

/-- A weight family $\gamma \in \mathcal{S}_{d,C}$ is a nonnegative weight on $\mathcal{U}_d$
satisfying $\sum_{v \in \mathcal{U}_d} C^{2|v|} \gamma_v < \infty$. -/
def IsSummableWeight {d : Dim} (C : ℝ) (γ : Subset d → ℝ) : Prop :=
  IsWeight γ ∧ Summable fun v : Subset d ↦ C ^ (2 * v.card) * γ v

theorem isSummableWeight_def {d : Dim} (C : ℝ) (γ : Subset d → ℝ) :
    IsSummableWeight C γ ↔ IsWeight γ ∧ Summable fun v : Subset d ↦ C ^ (2 * v.card) * γ v :=
  Iff.rfl

@[simp, grind =]
theorem isSummableWeight_iff {d : Dim} {C : ℝ} {γ : Subset d → ℝ} :
    IsSummableWeight C γ ↔ IsWeight γ ∧ Summable fun v : Subset d ↦ C ^ (2 * v.card) * γ v :=
  Iff.rfl

theorem IsSummableWeight.isWeight {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) : IsWeight γ := hγ.1

theorem IsSummableWeight.nonneg {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) (u : Subset d) : 0 ≤ γ u := hγ.1 u

theorem IsSummableWeight.summable {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) : Summable fun v : Subset d ↦ C ^ (2 * v.card) * γ v := hγ.2

/-- In finite dimension `Dim.fin n`, $\mathcal{S}_{d,C} = \mathcal{W}_d$. -/
theorem isSummableWeight_fin_iff {n : ℕ+} {C : ℝ} {γ : Subset (.fin n) → ℝ} :
    IsSummableWeight C γ ↔ IsWeight γ := ⟨fun h ↦ h.isWeight, fun h ↦ ⟨h, Summable.of_finite⟩⟩

/-- At `C = 1`, membership in $\mathcal{S}_{d,1}$ is ordinary summability of a weight. -/
theorem isSummableWeight_one_iff_summable {d : Dim} {γ : Subset d → ℝ} :
    IsSummableWeight 1 γ ↔ IsWeight γ ∧ Summable γ := by simp [isSummableWeight_iff]

/-- The zero weight belongs to $\mathcal{S}_{d,C}$ for every `d` and `C`. -/
theorem isSummableWeight_zero {d : Dim} (C : ℝ) : IsSummableWeight C (0 : Subset d → ℝ) :=
  ⟨isWeight_zero, by simp⟩

/-- Sum of two weights in $\mathcal{S}_{d,C}$ belongs to $\mathcal{S}_{d,C}$. -/
theorem IsSummableWeight.add {d : Dim} {C : ℝ} {γ₁ γ₂ : Subset d → ℝ}
    (h₁ : IsSummableWeight C γ₁) (h₂ : IsSummableWeight C γ₂) :
    IsSummableWeight C (γ₁ + γ₂) :=
  ⟨h₁.isWeight.add h₂.isWeight, by simpa [mul_add] using h₁.summable.add h₂.summable⟩

/-- Nonnegative scalar multiple of a weight in $\mathcal{S}_{d,C}$ belongs to
$\mathcal{S}_{d,C}$. -/
theorem IsSummableWeight.smul {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) {c : ℝ} (hc : 0 ≤ c) : IsSummableWeight C (c • γ) :=
  ⟨hγ.isWeight.smul hc,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using hγ.summable.mul_left c⟩

private lemma summable_ite_of_isSummableWeight {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) (P : Subset d → Prop) [DecidablePred P] :
    Summable fun v : Subset d ↦ if P v then C ^ (2 * v.card) * γ v else 0 :=
  Summable.of_nonneg_of_le
    (fun v ↦ by split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v);
      exact le_rfl])
    (fun v ↦ by split_ifs <;> [exact le_rfl;
      exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v)]) hγ.summable

/-- For $\gamma \in \mathcal{S}_{d,C}$, the subseries over $\{v \in \mathcal{U}_d : u \subseteq v\}$
is summable. -/
theorem IsSummableWeight.summable_subset {d : Dim} {C : ℝ} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) (u : Subset d) :
    Summable fun v : Subset d ↦ if u ⊆ v then C ^ (2 * v.card) * γ v else 0 :=
  summable_ite_of_isSummableWeight hγ (u ⊆ ·)

/-! ### The Sum Operator -/

/-- The sum operator $T^\uparrow_{d,C}$, given by
$(T^\uparrow_{d,C} \gamma)_u = \sum_{v \in \mathcal{U}_d,\, u \subseteq v} C^{2|v|} \gamma_v$. -/
noncomputable def sumOp {d : Dim} (C : ℝ) (γ : Subset d → ℝ) (u : Subset d) : ℝ :=
  ∑' v : Subset d, if u ⊆ v then C ^ (2 * v.card) * γ v else 0

theorem sumOp_def {d : Dim} (C : ℝ) (γ : Subset d → ℝ) :
    sumOp C γ = fun u ↦ ∑' v : Subset d, if u ⊆ v then C ^ (2 * v.card) * γ v else 0 := rfl

@[simp, grind =]
theorem sumOp_apply {d : Dim} (C : ℝ) (γ : Subset d → ℝ) (u : Subset d) :
    sumOp C γ u = ∑' v : Subset d, if u ⊆ v then C ^ (2 * v.card) * γ v else 0 := rfl

/-- Values of `sumOp C γ` are nonnegative for any weight `γ`. -/
theorem sumOp_nonneg {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsWeight γ) (u : Subset d) :
    0 ≤ sumOp C γ u :=
  sumOp_apply C γ u ▸ tsum_nonneg fun v ↦ by
    split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v); exact le_rfl]

/-- `sumOp C` maps weights in $\mathcal{W}_d$ to weights in $\mathcal{W}_d$. -/
theorem sumOp_isWeight {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsWeight γ) :
    IsWeight (sumOp C γ) := isWeight_iff.mpr fun u ↦ sumOp_nonneg hγ u

/-- Scaling reduction $T^\uparrow_{d,C} \gamma =
T^\uparrow_{d,1}(v \mapsto C^{2|v|} \gamma_v)$. -/
theorem sumOp_scale {d : Dim} (C : ℝ) (γ : Subset d → ℝ) :
    sumOp C γ = sumOp 1 (fun v ↦ C ^ (2 * v.card) * γ v) := by ext u; simp [sumOp_apply]

/-- On finite dimension `Dim.fin n`, `sumOp` evaluates as a finite sum over supersets of `u`. -/
theorem sumOp_fin_eq_sum {n : ℕ+} (C : ℝ) (γ : Subset (.fin n) → ℝ) (u : Subset (.fin n)) :
    sumOp C γ u = ∑ v ∈ Finset.univ with u ⊆ v, C ^ (2 * v.card) * γ v := by
  rw [sumOp_apply, tsum_fintype, Finset.sum_filter]

/-- Lower bound $(T^\uparrow_{d,C} \gamma)_u \ge C^{2|u|} \gamma_u$ for summable weights. -/
theorem sumOp_ge_self {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsSummableWeight C γ)
    (u : Subset d) : C ^ (2 * u.card) * γ u ≤ sumOp C γ u := by
  rw [sumOp_apply]
  simpa using (hγ.summable_subset u).le_tsum u fun v _ ↦ by
    split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v); exact le_rfl]

/-- Pointwise monotonicity of `sumOp C` on summable weights. -/
theorem sumOp_mono {d : Dim} {C : ℝ} {γ₁ γ₂ : Subset d → ℝ} (h₁ : IsSummableWeight C γ₁)
    (h₂ : IsSummableWeight C γ₂) (hle : ∀ v, γ₁ v ≤ γ₂ v) (u : Subset d) :
    sumOp C γ₁ u ≤ sumOp C γ₂ u :=
  (h₁.summable_subset u).tsum_le_tsum (fun v ↦ by
    split_ifs <;>
      [exact mul_le_mul_of_nonneg_left (hle v) (even_pow_nonneg C v.card); exact le_rfl])
    (h₂.summable_subset u)

/-- Every entry `(sumOp C γ) u` is bounded above by `(sumOp C γ) ∅`. -/
theorem sumOp_le_sumOp_empty {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsSummableWeight C γ)
    (u : Subset d) : sumOp C γ u ≤ sumOp C γ ∅ :=
  (hγ.summable_subset u).tsum_le_tsum (fun v ↦ by
    simp only [Finset.empty_subset, ↓reduceIte]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v)])
    (hγ.summable_subset ∅)

@[simp]
theorem sumOp_zero {d : Dim} (C : ℝ) : sumOp C (0 : Subset d → ℝ) = 0 := by
  ext u; simp [sumOp_apply]

/-- Additivity of `sumOp C` on summable weights. -/
theorem sumOp_add {d : Dim} {C : ℝ} {γ₁ γ₂ : Subset d → ℝ} (h₁ : IsSummableWeight C γ₁)
    (h₂ : IsSummableWeight C γ₂) : sumOp C (γ₁ + γ₂) = sumOp C γ₁ + sumOp C γ₂ := by
  ext u; simp only [sumOp_apply, Pi.add_apply]
  rw [show (fun v : Subset d ↦ if u ⊆ v then C ^ (2 * v.card) * (γ₁ v + γ₂ v) else 0) =
      fun v ↦ (if u ⊆ v then C ^ (2 * v.card) * γ₁ v else 0) +
        (if u ⊆ v then C ^ (2 * v.card) * γ₂ v else 0) from
      funext fun v ↦ by split_ifs <;> simp [mul_add],
    (h₁.summable_subset u).tsum_add (h₂.summable_subset u)]

/-- Homogeneity of `sumOp C` under scalar multiplication. -/
theorem sumOp_smul {d : Dim} (C c : ℝ) (γ : Subset d → ℝ) :
    sumOp C (c • γ) = c • sumOp C γ := by
  ext u; simp only [sumOp_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun v : Subset d ↦ if u ⊆ v then C ^ (2 * v.card) * (c * γ v) else 0) =
      fun v ↦ c * (if u ⊆ v then C ^ (2 * v.card) * γ v else 0) from
      funext fun v ↦ by split_ifs <;> ring, tsum_mul_left]

/-- For every $C > 0$, $T^\uparrow_{d,C}(\mathcal{S}_{d,C}) = T^\uparrow_{d,1}(\mathcal{S}_{d,1})$.
-/
theorem range_sumOp_eq_range_sumOp_one {d : Dim} {C : ℝ} (hC : 0 < C) :
    sumOp C '' {γ : Subset d → ℝ | IsSummableWeight C γ} =
      sumOp 1 '' {γ : Subset d → ℝ | IsSummableWeight 1 γ} := by
  ext η; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨fun v ↦ C ^ (2 * v.card) * γ v, isSummableWeight_one_iff_summable.mpr
      ⟨isWeight_iff.mpr fun v ↦ mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v),
        hγ.summable⟩, (sumOp_scale C γ).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hmul : (fun v : Subset d ↦ C ^ (2 * v.card) * ((C ^ (2 * v.card))⁻¹ * γ v)) = γ :=
      funext fun v ↦ by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hC.ne'), one_mul]
    refine ⟨fun v ↦ (C ^ (2 * v.card))⁻¹ * γ v, isSummableWeight_iff.mpr ⟨isWeight_iff.mpr fun v ↦
      mul_nonneg (inv_nonneg.mpr (even_pow_nonneg C v.card)) (hγ.nonneg v), ?_⟩, ?_⟩
    · rw [hmul]; exact (isSummableWeight_one_iff_summable.mp hγ).2
    · rw [sumOp_scale, hmul]

/-- Difference-operator representation $(\Delta_v (T^\uparrow_{d,C} \gamma))_u =
\sum_{w \in \mathcal{U}_d,\, u \subseteq w,\, w \cap v = \emptyset} C^{2|w|} \gamma_w$. -/
theorem diffOp_sumOp {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsSummableWeight C γ)
    (v u : Subset d) :
    diffOp v (sumOp C γ) u =
      ∑' w : Subset d, if u ⊆ w ∧ Disjoint w v then C ^ (2 * w.card) * γ w else 0 := by
  induction v using Finset.induction_on generalizing u with
  | empty => simp [sumOp_apply]
  | @insert s v hs ih =>
    rw [diffOp_insert, ih u, ih (insert s u), show
        (fun w : Subset d ↦ if u ⊆ w ∧ Disjoint w v then C ^ (2 * w.card) * γ w else 0) =
        fun w : Subset d ↦
          (if u ⊆ w ∧ Disjoint w (insert s v) then C ^ (2 * w.card) * γ w else 0) +
          (if insert s u ⊆ w ∧ Disjoint w v then C ^ (2 * w.card) * γ w else 0) from funext fun w ↦
        by by_cases hu : u ⊆ w <;> by_cases hdv : Disjoint w v <;> by_cases hsw : s ∈ w <;>
          simp [hu, hdv, hsw, Finset.disjoint_insert_right, Finset.insert_subset_iff],
      (summable_ite_of_isSummableWeight hγ _).tsum_add (summable_ite_of_isSummableWeight hγ _)]
    ring

private lemma sum_add_tail_eq_tsum {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable f) (F : Finset α) :
    (∑ x ∈ F, f x) + (∑' x : α, if x ∈ F then 0 else f x) = ∑' x : α, f x := by
  have hi1 : Summable fun x ↦ if x ∈ F then f x else 0 := Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> [exact hf_nonneg x; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg x]) hf
  have hi2 : Summable fun x ↦ if x ∈ F then 0 else f x := Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nonneg x])
    (fun x ↦ by split_ifs <;> [exact hf_nonneg x; exact le_rfl]) hf
  have h1 : (∑' x : α, if x ∈ F then f x else 0) = ∑ x ∈ F, f x :=
    (tsum_eq_sum (s := F) fun x hx ↦ by simp [hx]).trans
      (Finset.sum_congr rfl fun x hx ↦ by simp [hx])
  rw [← h1, ← hi1.tsum_add hi2]
  exact tsum_congr fun x ↦ by split_ifs <;> simp

private lemma tendsto_sumOp_one_directedFilter {γ : Subset .inf → ℝ}
    (hγ : IsSummableWeight 1 γ) : Filter.Tendsto (sumOp 1 γ) directedFilter (nhds 0) := by
  have hs : Summable γ := (isSummableWeight_one_iff_summable.mp hγ).2
  rw [tendsto_directedFilter_nhds_iff]; intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hs.hasSum ε hε
  have hsplit := sum_add_tail_eq_tsum hγ.nonneg hs F
  have hF_le := hF F le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs.sum_le_tsum F fun w _ ↦ hγ.nonneg w)),
    neg_sub] at hF_le
  refine ⟨F.sup maxIdx + 1, fun u hu ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (sumOp_nonneg hγ.isWeight u), sumOp_apply]
  have hi2 : Summable fun w : Subset .inf ↦ if w ∈ F then 0 else γ w := by
    simpa using summable_ite_of_isSummableWeight hγ (· ∉ F)
  refine lt_of_le_of_lt ((hγ.summable_subset u).tsum_le_tsum (fun w ↦ ?_) hi2) (by linarith)
  by_cases hwF : w ∈ F
  · have hnot : ¬ u ⊆ w := fun huw ↦
      have h1 : maxIdx u ≤ maxIdx w := maxIdx_mono huw
      have h2 : maxIdx w ≤ F.sup maxIdx := Finset.le_sup (f := maxIdx) hwF
      by omega
    simp [hnot, hwF]
  · simp only [hwF, ↓reduceIte, one_pow, one_mul]; split_ifs <;> [exact le_rfl; exact hγ.nonneg w]

private lemma isNullCompletelyMonotone_sumOp_one {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) : IsNullCompletelyMonotone (sumOp 1 γ) := by
  refine isNullCompletelyMonotone_iff.mpr ⟨isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ by
    rw [diffOp_sumOp hγ v u]
    exact tsum_nonneg fun w ↦ by
      split_ifs <;> [exact mul_nonneg (even_pow_nonneg 1 w.card) (hγ.nonneg w); exact le_rfl], ?_⟩
  cases d with | fin _ => trivial | inf => exact tendsto_sumOp_one_directedFilter hγ

/-- For every $C > 0$, $T^\uparrow_{d,C}(\mathcal{S}_{d,C}) \subseteq \mathcal{N}_d$. -/
theorem isNullCompletelyMonotone_sumOp {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hC : 0 < C)
    (hγ : IsSummableWeight C γ) : IsNullCompletelyMonotone (sumOp C γ) := by
  obtain ⟨η, hη, heq⟩ := (range_sumOp_eq_range_sumOp_one hC).subset ⟨γ, hγ, rfl⟩
  exact heq ▸ isNullCompletelyMonotone_sumOp_one hη

/-- For every $C > 0$, $T^\uparrow_{d,C}(\mathcal{S}_{d,C}) \subseteq \mathcal{M}_d$. -/
theorem isCompletelyMonotone_sumOp {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hC : 0 < C)
    (hγ : IsSummableWeight C γ) : IsCompletelyMonotone (sumOp C γ) :=
  (isNullCompletelyMonotone_sumOp hC hγ).isCompletelyMonotone

/-! ### Monotonicity of Prefix Differences and the Inverse Sum Operator -/

/-- For $\gamma \in \mathcal{M}_\infty$ and $u, v \in \mathcal{U}_\infty$,
$s \mapsto (\Delta_{[s] \setminus v} \gamma)_u$ is antitone on $\mathbb{N}_+$. -/
theorem antitone_diffOp_sdiff_prefixSet {γ : Subset .inf → ℝ} (hγ : IsCompletelyMonotone γ)
    (u v : Subset .inf) :
    Antitone fun s : ℕ+ ↦ diffOp (prefixSet .inf (Coord.mkInf s) \ v) γ u := fun _ _ hst ↦
  hγ.diffOp_antitone (Finset.sdiff_subset_sdiff (prefixSet_mono hst) Finset.Subset.rfl) u

/-- For $\gamma \in \mathcal{M}_\infty$, $(\Delta_{[s] \setminus v} \gamma)_u \in [0, \gamma_u]$. -/
theorem diffOp_sdiff_prefixSet_mem_Icc {γ : Subset .inf → ℝ} (hγ : IsCompletelyMonotone γ)
    (u v : Subset .inf) (s : ℕ+) :
    diffOp (prefixSet .inf (Coord.mkInf s) \ v) γ u ∈ Set.Icc 0 (γ u) :=
  ⟨hγ.diffOp_nonneg _ u, hγ.diffOp_le_self _ u⟩

/-- For $\gamma \in \mathcal{M}_\infty$ and $u, v \in \mathcal{U}_\infty$,
$s \mapsto (\Delta_{[s] \setminus v} \gamma)_u$ converges to its `Filter.limUnder` limit. -/
theorem tendsto_diffOp_sdiff_prefixSet {γ : Subset .inf → ℝ} (hγ : IsCompletelyMonotone γ)
    (u v : Subset .inf) :
    Filter.Tendsto (fun s : ℕ+ ↦ diffOp (prefixSet .inf (Coord.mkInf s) \ v) γ u) Filter.atTop
      (nhds (Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ v) γ u)) :=
  tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciInf (antitone_diffOp_sdiff_prefixSet hγ u v)
    ⟨0, Set.forall_mem_range.mpr fun s ↦ (diffOp_sdiff_prefixSet_mem_Icc hγ u v s).1⟩⟩

/-- The inverse sum operator $T^\downarrow_{d,C}$ on $\mathcal{M}_d$. -/
noncomputable def invSumOp {d : Dim} (C : ℝ) (γ : Subset d → ℝ) (u : Subset d) : ℝ :=
  (C ^ (2 * u.card))⁻¹ * match d with
    | .fin _ => diffOp (Finset.univ \ u) γ u
    | .inf => Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ u) γ u

theorem invSumOp_def {d : Dim} (C : ℝ) (γ : Subset d → ℝ) (u : Subset d) :
    invSumOp C γ u = (C ^ (2 * u.card))⁻¹ * match d with
      | .fin _ => diffOp (Finset.univ \ u) γ u
      | .inf => Filter.limUnder Filter.atTop fun s : ℕ+ ↦
          diffOp (prefixSet .inf (Coord.mkInf s) \ u) γ u := rfl

@[simp, grind =]
theorem invSumOp_fin {n : ℕ+} (C : ℝ) (γ : Subset (.fin n) → ℝ) (u : Subset (.fin n)) :
    invSumOp C γ u = (C ^ (2 * u.card))⁻¹ * diffOp (Finset.univ \ u) γ u := rfl

@[simp, grind =]
theorem invSumOp_inf (C : ℝ) (γ : Subset .inf → ℝ) (u : Subset .inf) :
    invSumOp C γ u = (C ^ (2 * u.card))⁻¹ * Filter.limUnder Filter.atTop fun s : ℕ+ ↦
      diffOp (prefixSet .inf (Coord.mkInf s) \ u) γ u := rfl

/-- Scaling formula $(T^\downarrow_{d,C} \gamma)_u = C^{-2|u|} (T^\downarrow_{d,1} \gamma)_u$. -/
theorem invSumOp_scale {d : Dim} (C : ℝ) (γ : Subset d → ℝ) (u : Subset d) :
    invSumOp C γ u = (C ^ (2 * u.card))⁻¹ * invSumOp 1 γ u := by cases d <;> simp

/-- Values of `invSumOp C γ` are nonnegative for completely monotone `γ`. -/
theorem invSumOp_nonneg {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ)
    (u : Subset d) : 0 ≤ invSumOp C γ u := by
  cases d with
  | fin _ => exact mul_nonneg (inv_nonneg.mpr (even_pow_nonneg C u.card)) (hγ.diffOp_nonneg _ u)
  | inf =>
    exact mul_nonneg (inv_nonneg.mpr (even_pow_nonneg C u.card))
      (ge_of_tendsto' (tendsto_diffOp_sdiff_prefixSet hγ u u)
        fun s ↦ (diffOp_sdiff_prefixSet_mem_Icc hγ u u s).1)

/-- `invSumOp C` maps $\mathcal{M}_d$ into $\mathcal{W}_d$. -/
theorem invSumOp_isWeight {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ) :
    IsWeight (invSumOp C γ) := isWeight_iff.mpr fun u ↦ invSumOp_nonneg hγ u

/-- Pointwise upper bound $(T^\downarrow_{d,C} \gamma)_u \le C^{-2|u|} \gamma_u$ for
completely monotone `γ`. -/
theorem invSumOp_le {d : Dim} {C : ℝ} {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ)
    (u : Subset d) : invSumOp C γ u ≤ (C ^ (2 * u.card))⁻¹ * γ u := by
  cases d with
  | fin _ =>
    exact mul_le_mul_of_nonneg_left (hγ.diffOp_le_self _ u)
      (inv_nonneg.mpr (even_pow_nonneg C u.card))
  | inf =>
    exact mul_le_mul_of_nonneg_left (le_of_tendsto' (tendsto_diffOp_sdiff_prefixSet hγ u u)
      fun s ↦ (diffOp_sdiff_prefixSet_mem_Icc hγ u u s).2)
      (inv_nonneg.mpr (even_pow_nonneg C u.card))

@[simp]
theorem invSumOp_zero {d : Dim} (C : ℝ) : invSumOp C (0 : Subset d → ℝ) = 0 := by
  ext u; cases d with
  | fin _ => simp
  | inf =>
    rw [invSumOp_inf, show (fun s : ℕ+ ↦ diffOp (prefixSet .inf (Coord.mkInf s) \ u)
        (0 : Subset .inf → ℝ) u) = fun _ ↦ 0 from funext fun s ↦ by simp,
      tendsto_const_nhds.limUnder_eq, mul_zero]; rfl

/-! ### Alternating-Sum Identities and Finite-Dimensional Bijectivity -/

private lemma subset_prefixSet_of_succPNat_le {u : Subset .inf} {s : ℕ+}
    (hs : (maxIdx u).succPNat ≤ s) : u ⊆ prefixSet .inf (Coord.mkInf s) := by
  rw [subset_prefixSet_iff_maxIdx_le, Coord.val_mkInf]
  exact (Nat.le_succ _).trans ((Nat.succPNat_coe (maxIdx u)).symm.le.trans hs)

private lemma sum_powerset_sdiff_eq_sum_filter {α : Type*} [DecidableEq α] (S u : Finset α)
    (hu : u ⊆ S) (f : Finset α → ℝ) :
    ∑ w ∈ (S \ u).powerset, f (u ∪ w) = ∑ v ∈ S.powerset with u ⊆ v, f v := by
  refine Finset.sum_bij (fun w _ ↦ u ∪ w) (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.union_subset hu ((Finset.mem_powerset.mp hw).trans Finset.sdiff_subset)),
    Finset.subset_union_left⟩) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · have hd₁ : Disjoint w₁ u := disjoint_sdiff_self_left.mono_left (Finset.mem_powerset.mp hw₁)
    have hd₂ : Disjoint w₂ u := disjoint_sdiff_self_left.mono_left (Finset.mem_powerset.mp hw₂)
    rw [← Finset.union_sdiff_cancel_left hd₁.symm, heq, Finset.union_sdiff_cancel_left hd₂.symm]
  · rw [Finset.mem_filter, Finset.mem_powerset] at hv
    exact ⟨v \ u, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hv.1 Finset.Subset.rfl),
      Finset.union_sdiff_of_subset hv.2⟩

/-- Expansion of $(\Delta_{[s] \setminus u} \gamma)_u$ as an alternating sum over
$\{v \in \mathcal{U}_s : u \subseteq v\}$ whenever $u \subseteq [s]$. -/
theorem diffOp_prefixSet_sdiff_eq_sum {d : Dim} (γ : Subset d → ℝ) {s : Coord d}
    {u : Subset d} (hu : u ⊆ prefixSet d s) :
    diffOp (prefixSet d s \ u) γ u =
      ∑ v ∈ (prefixSet d s).powerset with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * γ v := by
  rw [diffOp_apply, show ∑ w ∈ (prefixSet d s \ u).powerset, (-1 : ℝ) ^ w.card * γ (u ∪ w) =
      ∑ w ∈ (prefixSet d s \ u).powerset, (-1 : ℝ) ^ ((u ∪ w).card - u.card) * γ (u ∪ w) from
    Finset.sum_congr rfl fun w hw ↦ by
      rw [Finset.card_union_of_disjoint
        (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hw)),
        Nat.add_sub_cancel_left]]
  exact sum_powerset_sdiff_eq_sum_filter (prefixSet d s) u hu
    (fun v ↦ (-1 : ℝ) ^ (v.card - u.card) * γ v)

/-- Alternating-sum formula for `invSumOp` in finite dimension `Dim.fin n`. -/
theorem invSumOp_fin_eq_sum {n : ℕ+} (C : ℝ) (γ : Subset (.fin n) → ℝ) (u : Subset (.fin n)) :
    invSumOp C γ u = (C ^ (2 * u.card))⁻¹ *
      ∑ v ∈ Finset.univ with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * γ v := by
  rw [invSumOp_fin, ← prefixSet_eq_univ n,
    diffOp_prefixSet_sdiff_eq_sum γ (by rw [prefixSet_eq_univ n]; exact Finset.subset_univ u)]
  simp [prefixSet_eq_univ n]

/-- Limit representation of `invSumOp` in dimension `Dim.inf` via truncated alternating sums. -/
theorem invSumOp_inf_tendsto (C : ℝ) {γ : Subset .inf → ℝ} (hγ : IsCompletelyMonotone γ)
    (u : Subset .inf) :
    Filter.Tendsto (fun s : ℕ+ ↦ (C ^ (2 * u.card))⁻¹ *
      ∑ v ∈ (prefixSet .inf (Coord.mkInf s)).powerset with u ⊆ v,
        (-1 : ℝ) ^ (v.card - u.card) * γ v) Filter.atTop (nhds (invSumOp C γ u)) := by
  rw [invSumOp_inf]
  refine ((tendsto_diffOp_sdiff_prefixSet hγ u u).const_mul _).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (maxIdx u).succPNat] with s hs
  rw [diffOp_prefixSet_sdiff_eq_sum γ (subset_prefixSet_of_succPNat_le hs)]

private lemma sum_alternating_double_subset {d : Dim} (ρ : Subset d → ℝ) {Q P u : Subset d}
    (hQP : Q ⊆ P) (hu : u ⊆ Q) :
    ∑ v ∈ Q.powerset with u ⊆ v, ∑ w ∈ P.powerset with v ⊆ w, (-1 : ℝ) ^ v.card * ρ w =
      (-1 : ℝ) ^ u.card * ∑ v ∈ (P \ Q).powerset, ρ (u ∪ v) := by
  have hswap : (∑ v ∈ Q.powerset with u ⊆ v, ∑ w ∈ P.powerset with v ⊆ w,
        (-1 : ℝ) ^ v.card * ρ w) = ∑ w ∈ P.powerset with u ⊆ w,
        ρ w * ∑ v ∈ (w ∩ Q).powerset with u ⊆ v, (-1 : ℝ) ^ v.card := by
    simp only [Finset.sum_filter]
    have hl : (∑ v ∈ Q.powerset, if u ⊆ v then
          ∑ w ∈ P.powerset, if v ⊆ w then (-1 : ℝ) ^ v.card * ρ w else 0 else 0) =
        ∑ v ∈ Q.powerset, ∑ w ∈ P.powerset,
          if u ⊆ v ∧ v ⊆ w then (-1 : ℝ) ^ v.card * ρ w else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by by_cases h : u ⊆ v <;> simp [h]
    have hr : (∑ w ∈ P.powerset, if u ⊆ w then
          ρ w * ∑ v ∈ (w ∩ Q).powerset, if u ⊆ v then (-1 : ℝ) ^ v.card else 0 else 0) =
        ∑ w ∈ P.powerset, ∑ v ∈ Q.powerset,
          if u ⊆ v ∧ v ⊆ w then (-1 : ℝ) ^ v.card * ρ w else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u ⊆ w
      · simp only [huw, ↓reduceIte]
        calc ρ w * ∑ v ∈ (w ∩ Q).powerset, (if u ⊆ v then (-1 : ℝ) ^ v.card else 0)
            = ∑ v ∈ (w ∩ Q).powerset,
                if u ⊆ v ∧ v ⊆ w then (-1 : ℝ) ^ v.card * ρ w else 0 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv ↦ by
                have hvw := (Finset.mem_powerset.mp hv).trans Finset.inter_subset_left
                by_cases huv : u ⊆ v <;> simp [huv, hvw, mul_comm]
          _ = ∑ v ∈ Q.powerset, if u ⊆ v ∧ v ⊆ w then (-1 : ℝ) ^ v.card * ρ w else 0 :=
              Finset.sum_subset (Finset.powerset_mono.mpr Finset.inter_subset_right) fun v hv hnot ↦
                by have : ¬ (u ⊆ v ∧ v ⊆ w) := fun ⟨_, hvw⟩ ↦ hnot (Finset.mem_powerset.mpr
                    (Finset.subset_inter hvw (Finset.mem_powerset.mp hv))); simp [this]
      · simp only [huw, ↓reduceIte]
        exact (Finset.sum_eq_zero fun v _ ↦ by
          by_cases hvw : v ⊆ w
          · simp [show ¬ u ⊆ v from fun h ↦ huw (h.trans hvw)]
          · simp [hvw]).symm
    rw [hl, hr, Finset.sum_comm]
  have hinner : ∀ w ∈ P.powerset.filter (u ⊆ ·),
      ρ w * (∑ v ∈ (w ∩ Q).powerset with u ⊆ v, (-1 : ℝ) ^ v.card) =
      if w ∩ Q = u then (-1 : ℝ) ^ u.card * ρ w else 0 := by
    intro w hw
    have huwQ : u ⊆ w ∩ Q := Finset.subset_inter (Finset.mem_filter.mp hw).2 hu
    rw [← sum_powerset_sdiff_eq_sum_filter (w ∩ Q) u huwQ (fun v ↦ (-1 : ℝ) ^ v.card),
      show ∑ v' ∈ ((w ∩ Q) \ u).powerset, (-1 : ℝ) ^ (u ∪ v').card =
        (-1 : ℝ) ^ u.card * ∑ v' ∈ ((w ∩ Q) \ u).powerset, (-1 : ℝ) ^ v'.card from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' hv' ↦ by
        rw [Finset.card_union_of_disjoint
          (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hv')), pow_add]]
    by_cases hne : ((w ∩ Q) \ u).Nonempty
    · have hsum0 : (∑ v' ∈ ((w ∩ Q) \ u).powerset, (-1 : ℝ) ^ v'.card) = 0 := by
        exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
      have hne_eq : w ∩ Q ≠ u := fun heq ↦ by
        obtain ⟨x, hx⟩ := hne; rw [heq, Finset.sdiff_self] at hx; exact Finset.notMem_empty x hx
      simp [hsum0, hne_eq]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      simp [le_antisymm hne huwQ, mul_comm]
  rw [hswap, Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun w _ ↦ w \ Q) (fun w hw ↦ by
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hw
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hw.1.1 Finset.Subset.rfl))
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hw₁ hw₂
      rw [← Finset.sdiff_union_inter w₁ Q, hw₁.2, heq, ← hw₂.2, Finset.sdiff_union_inter])
    (fun v hv ↦ by
      have hv' := Finset.mem_powerset.mp hv
      have hdvQ : Disjoint v Q := disjoint_sdiff_self_left.mono_left hv'
      exact ⟨u ∪ v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hu.trans hQP) (hv'.trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩, by rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hu, Finset.disjoint_iff_inter_eq_empty.mp hdvQ,
          Finset.union_empty]⟩,
        by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hu,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hdvQ]⟩)
    (fun w hw ↦ by rw [← (Finset.mem_filter.mp hw).2, Finset.union_comm, Finset.sdiff_union_inter])

/-- Alternating double-sum cancellation identity over prefixes $[q] \subseteq [p]$ for any
$u \subseteq [q]$. -/
theorem sum_alternating_double_prefixSet {d : Dim} (ρ : Subset d → ℝ) {q p : Coord d}
    (hqp : q ≤ p) {u : Subset d} (hu : u ⊆ prefixSet d q) :
    ∑ v ∈ (prefixSet d q).powerset with u ⊆ v,
      ∑ w ∈ (prefixSet d p).powerset with v ⊆ w, (-1 : ℝ) ^ v.card * ρ w =
      (-1 : ℝ) ^ u.card * ∑ v ∈ (prefixSet d p \ prefixSet d q).powerset, ρ (u ∪ v) :=
  sum_alternating_double_subset ρ (prefixSet_mono hqp) hu

private lemma neg_one_pow_sub {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℝ) ^ (b - a) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  nth_rw 2 [← Nat.add_sub_of_le hab]; rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- Left-inverse identity $T^\downarrow_{d,C} (T^\uparrow_{d,C} \gamma) = \gamma$ in finite
dimension `Dim.fin n` for any $C > 0$. -/
theorem invSumOp_sumOp_fin {n : ℕ+} {C : ℝ} (hC : 0 < C) (γ : Subset (.fin n) → ℝ) :
    invSumOp C (sumOp C γ) = γ := by
  ext u; rw [invSumOp_fin_eq_sum]
  set top : Coord (.fin n) := Coord.mkFin n le_rfl
  have hpref : prefixSet (.fin n) top = Finset.univ := prefixSet_eq_univ n
  have hsum_congr :
      (∑ v ∈ Finset.univ with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * sumOp C γ v) =
      (-1 : ℝ) ^ u.card * ∑ v ∈ (prefixSet (.fin n) top).powerset with u ⊆ v,
        ∑ w ∈ (prefixSet (.fin n) top).powerset with v ⊆ w,
          (-1 : ℝ) ^ v.card * (C ^ (2 * w.card) * γ w) := by
    rw [Finset.mul_sum, hpref, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [sumOp_fin_eq_sum, neg_one_pow_sub (Finset.card_le_card (Finset.mem_filter.mp hv).2),
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsum_congr, sum_alternating_double_prefixSet (fun w ↦ C ^ (2 * w.card) * γ w) le_rfl
    (by rw [hpref]; exact Finset.subset_univ u),
    Finset.sdiff_self, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty]
  calc (C ^ (2 * u.card))⁻¹ * ((-1 : ℝ) ^ u.card * ((-1 : ℝ) ^ u.card * (C ^ (2 * u.card) * γ u)))
      = (C ^ (2 * u.card))⁻¹ * (((-1 : ℝ) ^ u.card * (-1 : ℝ) ^ u.card) *
          (C ^ (2 * u.card) * γ u)) := by ring
    _ = γ u := by rw [neg_one_pow_sq, one_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hC.ne'),
        one_mul]

/-- Right-inverse identity $T^\uparrow_{d,C} (T^\downarrow_{d,C} \gamma) = \gamma$ in finite
dimension `Dim.fin n` for any $C > 0$. -/
theorem sumOp_invSumOp_fin {n : ℕ+} {C : ℝ} (hC : 0 < C) (γ : Subset (.fin n) → ℝ) :
    sumOp C (invSumOp C γ) = γ := by
  ext u; rw [sumOp_fin_eq_sum]
  set top : Coord (.fin n) := Coord.mkFin n le_rfl
  have hpref : prefixSet (.fin n) top = Finset.univ := prefixSet_eq_univ n
  have hsum_congr :
      (∑ v ∈ Finset.univ with u ⊆ v, C ^ (2 * v.card) * invSumOp C γ v) =
      ∑ v ∈ (prefixSet (.fin n) top).powerset with u ⊆ v,
        ∑ w ∈ (prefixSet (.fin n) top).powerset with v ⊆ w,
          (-1 : ℝ) ^ v.card * ((-1 : ℝ) ^ w.card * γ w) := by
    rw [hpref, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [invSumOp_fin_eq_sum, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hC.ne'), one_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [neg_one_pow_sub (Finset.card_le_card (Finset.mem_filter.mp hw).2)]; ring
  rw [hsum_congr, sum_alternating_double_prefixSet (fun w ↦ (-1 : ℝ) ^ w.card * γ w) le_rfl
    (by rw [hpref]; exact Finset.subset_univ u), Finset.sdiff_self, Finset.powerset_empty,
    Finset.sum_singleton, Finset.union_empty, ← mul_assoc, neg_one_pow_sq, one_mul]

/-- In finite dimension `Dim.fin n`, `sumOp C` is a bijection from $\mathcal{S}_{d,C}$ onto
$\mathcal{M}_d$ for any $C > 0$. -/
theorem sumOp_bijOn_fin {n : ℕ+} {C : ℝ} (hC : 0 < C) :
    Set.BijOn (sumOp (d := .fin n) C) {γ | IsSummableWeight C γ} {γ | IsCompletelyMonotone γ} :=
  Set.BijOn.mk (fun _ hγ ↦ isCompletelyMonotone_sumOp hC hγ)
    (fun γ₁ _ γ₂ _ heq ↦ by rw [← invSumOp_sumOp_fin hC γ₁, heq, invSumOp_sumOp_fin hC γ₂])
    (fun γ hγ ↦ ⟨invSumOp C γ, isSummableWeight_fin_iff.mpr (invSumOp_isWeight hγ),
      sumOp_invSumOp_fin hC γ⟩)

/-- In finite dimension `Dim.fin n`, `invSumOp C` and `sumOp C` are two-sided inverses between
$\mathcal{S}_{d,C}$ and $\mathcal{M}_d$ for any $C > 0$. -/
theorem sumOp_invOn_fin {n : ℕ+} {C : ℝ} (hC : 0 < C) :
    Set.InvOn (invSumOp (d := .fin n) C) (sumOp (d := .fin n) C)
      {γ | IsSummableWeight C γ} {γ | IsCompletelyMonotone γ} :=
  ⟨fun γ _ ↦ invSumOp_sumOp_fin hC γ, fun γ _ ↦ sumOp_invSumOp_fin hC γ⟩

/-! ### Infinite Dimension: $\mathcal{P}_\infty$, $\mathcal{A}_\infty$, and Range Characterization
-/

/-- The class $\mathcal{P}_\infty$ of summable completely monotone weights on $\mathcal{U}_\infty$.
-/
def IsFiniteSumCM (γ : Subset .inf → ℝ) : Prop := IsCompletelyMonotone γ ∧ Summable γ

theorem isFiniteSumCM_def (γ : Subset .inf → ℝ) :
    IsFiniteSumCM γ ↔ IsCompletelyMonotone γ ∧ Summable γ := Iff.rfl

@[simp, grind =]
theorem isFiniteSumCM_iff {γ : Subset .inf → ℝ} :
    IsFiniteSumCM γ ↔ IsCompletelyMonotone γ ∧ Summable γ := Iff.rfl

theorem IsFiniteSumCM.isCompletelyMonotone {γ : Subset .inf → ℝ} (hγ : IsFiniteSumCM γ) :
    IsCompletelyMonotone γ := hγ.1

theorem IsFiniteSumCM.summable {γ : Subset .inf → ℝ} (hγ : IsFiniteSumCM γ) : Summable γ := hγ.2

/-- The class $\mathcal{A}_\infty$ of $\sigma$-continuous completely monotone weights on
$\mathcal{U}_\infty$. -/
def IsSigmaContCM (γ : Subset .inf → ℝ) : Prop :=
  IsCompletelyMonotone γ ∧ ∀ u : Subset .inf, Filter.Tendsto (fun r : ℕ+ ↦
    Filter.limUnder Filter.atTop fun s : ℕ+ ↦
      diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
    Filter.atTop (nhds (γ u))

theorem isSigmaContCM_def (γ : Subset .inf → ℝ) :
    IsSigmaContCM γ ↔ IsCompletelyMonotone γ ∧ ∀ u : Subset .inf, Filter.Tendsto (fun r : ℕ+ ↦
      Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
      Filter.atTop (nhds (γ u)) := Iff.rfl

@[simp, grind =]
theorem isSigmaContCM_iff {γ : Subset .inf → ℝ} :
    IsSigmaContCM γ ↔ IsCompletelyMonotone γ ∧ ∀ u : Subset .inf, Filter.Tendsto (fun r : ℕ+ ↦
      Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
      Filter.atTop (nhds (γ u)) := Iff.rfl

theorem IsSigmaContCM.isCompletelyMonotone {γ : Subset .inf → ℝ} (hγ : IsSigmaContCM γ) :
    IsCompletelyMonotone γ := hγ.1

theorem IsSigmaContCM.tendsto {γ : Subset .inf → ℝ} (hγ : IsSigmaContCM γ) (u : Subset .inf) :
    Filter.Tendsto (fun r : ℕ+ ↦ Filter.limUnder Filter.atTop fun s : ℕ+ ↦
      diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
      Filter.atTop (nhds (γ u)) := hγ.2 u

private lemma tendsto_powerset_prefixSet_atTop :
    Filter.Tendsto (fun r : ℕ+ ↦ (prefixSet .inf (Coord.mkInf r)).powerset)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨(F.sup maxIdx).succPNat, fun r hr v hv ↦ ?_⟩
  rw [Finset.mem_powerset, subset_prefixSet_iff_maxIdx_le, Coord.val_mkInf]
  exact (Finset.le_sup (f := maxIdx) hv).trans ((by simp [Nat.succPNat_coe] :
    F.sup maxIdx ≤ ((F.sup maxIdx).succPNat : ℕ)).trans hr)

private lemma invSumOp_one_isSummableWeight_and_sumOp_invSumOp_inf {γ : Subset .inf → ℝ}
    (hγ : IsCompletelyMonotone γ) :
    IsSummableWeight 1 (invSumOp 1 γ) ∧
      (∀ u : Subset .inf, Filter.Tendsto (fun r : ℕ+ ↦ Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
        Filter.atTop (nhds (sumOp 1 (invSumOp 1 γ) u))) ∧
      ∀ u : Subset .inf, sumOp 1 (invSumOp 1 γ) u ≤ γ u := by
  let γlo : Subset .inf → ℝ := invSumOp 1 γ
  let L : ℕ+ → Subset .inf → ℝ := fun r u ↦ Filter.limUnder Filter.atTop fun s : ℕ+ ↦
    diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u
  have hA : ∀ (r : ℕ+) (u : Subset .inf), u ⊆ prefixSet .inf (Coord.mkInf r) →
      (∑ v ∈ (prefixSet .inf (Coord.mkInf r)).powerset with u ⊆ v, γlo v) = L r u := by
    intro r u hur
    have hlim := tendsto_finsetSum ((prefixSet .inf (Coord.mkInf r)).powerset.filter (u ⊆ ·))
      fun v _ ↦ by simpa only [one_pow, inv_one, one_mul] using invSumOp_inf_tendsto 1 hγ v
    refine tendsto_nhds_unique (hlim.congr' ?_)
      (tendsto_diffOp_sdiff_prefixSet hγ u (prefixSet .inf (Coord.mkInf r)))
    filter_upwards [Filter.eventually_ge_atTop r] with s hrs
    rw [show (∑ v ∈ (prefixSet .inf (Coord.mkInf r)).powerset with u ⊆ v,
          ∑ w ∈ (prefixSet .inf (Coord.mkInf s)).powerset with v ⊆ w,
            (-1 : ℝ) ^ (w.card - v.card) * γ w) =
        ∑ v ∈ (prefixSet .inf (Coord.mkInf r)).powerset with u ⊆ v,
          ∑ w ∈ (prefixSet .inf (Coord.mkInf s)).powerset with v ⊆ w,
            (-1 : ℝ) ^ v.card * ((-1 : ℝ) ^ w.card * γ w) from
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w hw ↦ by
        rw [neg_one_pow_sub (Finset.card_le_card (Finset.mem_filter.mp hw).2), mul_assoc],
      sum_alternating_double_prefixSet (fun w ↦ (-1 : ℝ) ^ w.card * γ w) hrs hur,
      diffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [Finset.card_union_of_disjoint ((disjoint_sdiff_self_right.mono_right
        (Finset.mem_powerset.mp hv)).mono_left hur), pow_add, ← mul_assoc, ← mul_assoc,
        neg_one_pow_sq, one_mul]
  have hL_le : ∀ (r : ℕ+) (u : Subset .inf), L r u ≤ γ u := fun r u ↦
    le_of_tendsto' (tendsto_diffOp_sdiff_prefixSet hγ u (prefixSet .inf (Coord.mkInf r)))
      fun s ↦ (diffOp_sdiff_prefixSet_mem_Icc hγ u _ s).2
  have hsum_lo : Summable γlo := by
    refine summable_of_sum_le (c := γ ∅) (fun v ↦ invSumOp_nonneg hγ v) fun F ↦ ?_
    set r : ℕ+ := (F.sup maxIdx).succPNat
    have hFsub : F ⊆ (prefixSet .inf (Coord.mkInf r)).powerset := fun v hv ↦ by
      rw [Finset.mem_powerset, subset_prefixSet_iff_maxIdx_le, Coord.val_mkInf]
      exact (Finset.le_sup (f := maxIdx) hv).trans (by simp [r, Nat.succPNat_coe])
    calc ∑ v ∈ F, γlo v ≤ ∑ v ∈ (prefixSet .inf (Coord.mkInf r)).powerset, γlo v :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub fun v _ _ ↦ invSumOp_nonneg hγ v
      _ = ∑ v ∈ (prefixSet .inf (Coord.mkInf r)).powerset with ∅ ⊆ v, γlo v := by simp
      _ = L r ∅ := hA r ∅ (Finset.empty_subset _)
      _ ≤ γ ∅ := hL_le r ∅
  have hS : IsSummableWeight 1 γlo :=
    isSummableWeight_one_iff_summable.mpr ⟨invSumOp_isWeight hγ, hsum_lo⟩
  have ht_L : ∀ u, Filter.Tendsto (fun r : ℕ+ ↦ L r u) Filter.atTop (nhds (sumOp 1 γlo u)) :=
    fun u ↦ ((hS.summable_subset u).hasSum.comp tendsto_powerset_prefixSet_atTop).congr'
      (by filter_upwards [Filter.eventually_ge_atTop (maxIdx u).succPNat] with r hr
          simp only [one_pow, one_mul, ← Finset.sum_filter]
          exact hA r u (subset_prefixSet_of_succPNat_le hr))
  exact ⟨hS, ht_L, fun u ↦ le_of_tendsto' (ht_L u) fun r ↦ hL_le r u⟩

/-- For $d = \infty$, $C > 0$, and $\gamma \in \mathcal{M}_\infty$,
$T^\downarrow_{\infty,C} \gamma \in \mathcal{S}_{\infty,C}$ and
$(T^\uparrow_{\infty,C} \circ T^\downarrow_{\infty,C}) \gamma =
\lim_{r \to \infty} \lim_{s \to \infty} \Delta_{[s] \setminus [r]} \gamma \le \gamma$. -/
theorem invSumOp_isSummableWeight_and_sumOp_invSumOp_inf {C : ℝ} (hC : 0 < C)
    {γ : Subset .inf → ℝ} (hγ : IsCompletelyMonotone γ) :
    IsSummableWeight C (invSumOp C γ) ∧
      (∀ u : Subset .inf, Filter.Tendsto (fun r : ℕ+ ↦ Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u)
        Filter.atTop (nhds (sumOp C (invSumOp C γ) u))) ∧
      ∀ u : Subset .inf, sumOp C (invSumOp C γ) u ≤ γ u := by
  obtain ⟨hS1, ht1, hle1⟩ := invSumOp_one_isSummableWeight_and_sumOp_invSumOp_inf hγ
  have hmul_eq : (fun v : Subset .inf ↦ C ^ (2 * v.card) * invSumOp C γ v) = invSumOp 1 γ :=
    funext fun v ↦ by rw [invSumOp_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hC.ne'),
      one_mul]
  have hsum_eq : sumOp C (invSumOp C γ) = sumOp 1 (invSumOp 1 γ) := by rw [sumOp_scale, hmul_eq]
  refine ⟨⟨invSumOp_isWeight hγ, hmul_eq ▸ (isSummableWeight_one_iff_summable.mp hS1).2⟩,
    fun u ↦ ?_, fun u ↦ ?_⟩ <;> rw [hsum_eq]
  · exact ht1 u
  · exact hle1 u

/-- Characterization of $\mathcal{A}_\infty$ as fixed points of
$T^\uparrow_{\infty,C} \circ T^\downarrow_{\infty,C}$ within $\mathcal{M}_\infty$. -/
theorem isSigmaContCM_iff_sumOp_invSumOp {C : ℝ} (hC : 0 < C) {γ : Subset .inf → ℝ} :
    IsSigmaContCM γ ↔ IsCompletelyMonotone γ ∧ sumOp C (invSumOp C γ) = γ := by
  constructor
  · intro hγ
    obtain ⟨_, ht, _⟩ := invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hγ.isCompletelyMonotone
    exact ⟨hγ.isCompletelyMonotone, funext fun u ↦ tendsto_nhds_unique (ht u) (hγ.tendsto u)⟩
  · rintro ⟨hcm, heq⟩
    obtain ⟨_, ht, _⟩ := invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hcm
    exact isSigmaContCM_iff.mpr ⟨hcm, fun u ↦ by have h := ht u; rwa [heq] at h⟩

private lemma tendsto_tail_prefixSet_zero {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ) :
    Filter.Tendsto (fun s : ℕ+ ↦ ∑' w : Subset .inf,
      if w ∈ (prefixSet .inf (Coord.mkInf s)).powerset then 0 else γ w)
      Filter.atTop (nhds 0) := by
  have hs : Summable γ := (isSummableWeight_one_iff_summable.mp hγ).2
  have hsub : Filter.Tendsto (fun s : ℕ+ ↦ (∑' w : Subset .inf, γ w) -
      ∑ w ∈ (prefixSet .inf (Coord.mkInf s)).powerset, γ w) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (tendsto_const_nhds (x := ∑' w : Subset .inf, γ w)).sub
        (hs.hasSum.comp tendsto_powerset_prefixSet_atTop)
  exact hsub.congr fun s ↦ by
    linarith [sum_add_tail_eq_tsum hγ.nonneg hs (prefixSet .inf (Coord.mkInf s)).powerset]

private lemma sum_union_erase_empty_le_tail {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ)
    {u : Subset .inf} {r s : ℕ+} (hur : u ⊆ prefixSet .inf (Coord.mkInf r)) :
    ∑ v ∈ ((prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)).powerset).erase ∅,
      γ (u ∪ v) ≤
      ∑' z : Subset .inf, if z ∈ (prefixSet .inf (Coord.mkInf r)).powerset then 0 else γ z := by
  set P := (prefixSet .inf (Coord.mkInf r)).powerset
  set S := (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)).powerset
  have hdisj_u : ∀ v ∈ S.erase ∅, Disjoint v u := fun v hv ↦
    (disjoint_sdiff_self_left.mono_left
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv))).mono_right hur
  have hinj : ∀ v₁ ∈ S.erase ∅, ∀ v₂ ∈ S.erase ∅, u ∪ v₁ = u ∪ v₂ → v₁ = v₂ :=
    fun v₁ hv₁ v₂ hv₂ heq ↦ by rw [← Finset.union_sdiff_cancel_left (hdisj_u v₁ hv₁).symm, heq,
      Finset.union_sdiff_cancel_left (hdisj_u v₂ hv₂).symm]
  have hsum_img : ∑ v ∈ S.erase ∅, γ (u ∪ v) =
      ∑ z ∈ (S.erase ∅).image (u ∪ ·), if z ∈ P then 0 else γ z := by
    refine Eq.trans ?_ (Finset.sum_image (f := fun z ↦ if z ∈ P then 0 else γ z) hinj).symm
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨j, hjv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
    have hj_not : j ∉ prefixSet .inf (Coord.mkInf r) :=
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv) hjv)).2
    simp [show u ∪ v ∉ P from fun hmem ↦
      hj_not (Finset.mem_powerset.mp hmem (Finset.mem_union_right u hjv))]
  rw [hsum_img]
  exact (by simpa using summable_ite_of_isSummableWeight hγ (· ∉ P) :
    Summable fun z : Subset .inf ↦ if z ∈ P then 0 else γ z).sum_le_tsum _ fun z _ ↦ by
      split_ifs <;> [exact le_rfl; exact hγ.nonneg z]

private lemma invSumOp_sumOp_inf_one {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ) :
    invSumOp 1 (sumOp 1 γ) = γ := by
  have hcm : IsCompletelyMonotone (sumOp 1 γ) :=
    (isNullCompletelyMonotone_sumOp_one hγ).isCompletelyMonotone
  ext u
  let A : ℕ+ → ℝ := fun s ↦ ∑ v ∈ (prefixSet .inf (Coord.mkInf s)).powerset with u ⊆ v,
    (-1 : ℝ) ^ (v.card - u.card) * sumOp 1 γ v
  have hA_lim : Filter.Tendsto A Filter.atTop (nhds (invSumOp 1 (sumOp 1 γ) u)) := by
    simpa [A] using invSumOp_inf_tendsto 1 hcm u
  let a : ℕ+ → ℕ+ → ℝ := fun s r ↦
    ∑ v ∈ (prefixSet .inf (Coord.mkInf r) \ prefixSet .inf (Coord.mkInf s)).powerset, γ (u ∪ v)
  have ha_lim : ∀ s : ℕ+, u ⊆ prefixSet .inf (Coord.mkInf s) →
      Filter.Tendsto (a s) Filter.atTop (nhds (A s)) := by
    intro s hus
    have hterm : ∀ v ∈ (prefixSet .inf (Coord.mkInf s)).powerset.filter (u ⊆ ·),
        Filter.Tendsto (fun r : ℕ+ ↦ ∑ w ∈ (prefixSet .inf (Coord.mkInf r)).powerset with v ⊆ w,
          (-1 : ℝ) ^ v.card * γ w) Filter.atTop (nhds ((-1 : ℝ) ^ v.card * sumOp 1 γ v)) :=
      fun v _ ↦ (((hγ.summable_subset v).hasSum.comp tendsto_powerset_prefixSet_atTop).const_mul
        ((-1 : ℝ) ^ v.card)).congr fun r ↦ by
        simp only [Function.comp_apply, one_pow, one_mul, ← Finset.sum_filter, Finset.mul_sum]
    have hmul := (tendsto_finsetSum _ hterm).const_mul ((-1 : ℝ) ^ u.card)
    rw [show (-1 : ℝ) ^ u.card * ∑ v ∈ (prefixSet .inf (Coord.mkInf s)).powerset with u ⊆ v,
        (-1 : ℝ) ^ v.card * sumOp 1 γ v = A s from by
      simp only [A, Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv ↦ by
        rw [neg_one_pow_sub (Finset.card_le_card (Finset.mem_filter.mp hv).2), mul_assoc]] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop s] with r hsr
    have hqp : Coord.mkInf s ≤ Coord.mkInf r := hsr
    rw [sum_alternating_double_prefixSet γ hqp hus, ← mul_assoc, neg_one_pow_sq, one_mul]
  let B : ℕ+ → ℝ := fun s ↦
    ∑' w : Subset .inf, if w ∈ (prefixSet .inf (Coord.mkInf s)).powerset then 0 else γ w
  have hA_bounds : ∀ᶠ s in Filter.atTop, γ u ≤ A s ∧ A s ≤ γ u + B s := by
    filter_upwards [Filter.eventually_ge_atTop (maxIdx u).succPNat] with s hs
    have hus := subset_prefixSet_of_succPNat_le hs
    have ha_b : ∀ r : ℕ+, γ u ≤ a s r ∧ a s r ≤ γ u + B s := fun r ↦ by
      set S := (prefixSet .inf (Coord.mkInf r) \ prefixSet .inf (Coord.mkInf s)).powerset
      have hdecomp : a s r = γ u + ∑ v ∈ S.erase ∅, γ (u ∪ v) := by
        change ∑ v ∈ S, γ (u ∪ v) = γ u + ∑ v ∈ S.erase ∅, γ (u ∪ v)
        rw [← Finset.add_sum_erase S (fun v ↦ γ (u ∪ v))
          (Finset.mem_powerset.mpr (Finset.empty_subset _)), Finset.union_empty]
      have hnonneg : 0 ≤ ∑ v ∈ S.erase ∅, γ (u ∪ v) :=
        Finset.sum_nonneg fun v _ ↦ hγ.nonneg (u ∪ v)
      exact ⟨by linarith, by linarith [sum_union_erase_empty_le_tail hγ (s := r) hus]⟩
    exact ⟨ge_of_tendsto' (ha_lim s hus) fun r ↦ (ha_b r).1,
      le_of_tendsto' (ha_lim s hus) fun r ↦ (ha_b r).2⟩
  exact tendsto_nhds_unique hA_lim (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := γ u)).add (tendsto_tail_prefixSet_zero hγ))
    (hA_bounds.mono fun _ h ↦ h.1) (hA_bounds.mono fun _ h ↦ h.2))

/-- Left-inverse identity $T^\downarrow_{\infty,C} (T^\uparrow_{\infty,C} \gamma) = \gamma$ for
every $C > 0$ and $\gamma \in \mathcal{S}_{\infty,C}$. -/
theorem invSumOp_sumOp_inf {C : ℝ} (hC : 0 < C) {γ : Subset .inf → ℝ}
    (hγ : IsSummableWeight C γ) : invSumOp C (sumOp C γ) = γ := by
  let γ' : Subset .inf → ℝ := fun v ↦ C ^ (2 * v.card) * γ v
  have hγ' : IsSummableWeight 1 γ' := isSummableWeight_one_iff_summable.mpr
    ⟨isWeight_iff.mpr fun v ↦ mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v), hγ.summable⟩
  ext u; rw [invSumOp_scale, sumOp_scale, invSumOp_sumOp_inf_one hγ']
  dsimp only [γ']; rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hC.ne'), one_mul]

/-- Inclusion $\mathcal{A}_\infty \subseteq T^\uparrow_{\infty,C}(\mathcal{S}_{\infty,C})$ for
any $C > 0$. -/
theorem isSigmaContCM_subset_range_sumOp {C : ℝ} (hC : 0 < C) :
    {γ : Subset .inf → ℝ | IsSigmaContCM γ} ⊆ sumOp C '' {γ | IsSummableWeight C γ} := fun γ hγ ↦
  ⟨invSumOp C γ, (invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hγ.isCompletelyMonotone).1,
    ((isSigmaContCM_iff_sumOp_invSumOp hC).mp hγ).2⟩

private lemma diffOp_prod_of_disjoint {d : Dim} (a : Coord d → ℝ) {u v : Subset d}
    (huv : Disjoint u v) :
    diffOp v (fun w ↦ ∏ j ∈ w, a j) u = (∏ j ∈ u, a j) * ∏ j ∈ v, (1 - a j) := by
  induction v using Finset.induction_on generalizing u with
  | empty => simp
  | @insert s v hs ih =>
    have hsu : s ∉ u := Finset.disjoint_right.mp huv (Finset.mem_insert_self s v)
    have huv' : Disjoint u v := huv.mono_right (Finset.subset_insert s v)
    rw [diffOp_insert, ih huv', ih (Finset.disjoint_insert_left.mpr ⟨hs, huv'⟩),
      Finset.prod_insert hsu, Finset.prod_insert hs]; ring

private lemma prod_Icc_pnat_one_sub_inv {m s : ℕ+} (hm : 2 ≤ (m : ℕ)) (hms : m ≤ s) :
    ∏ k ∈ Finset.Icc m s, (1 - 1 / (k : ℝ)) = ((m : ℝ) - 1) / (s : ℝ) := by
  have hs_le : (m : ℕ) ≤ (s : ℕ) := hms
  rw [show ∏ k ∈ Finset.Icc m s, (1 - 1 / (k : ℝ)) =
      ∏ k ∈ Finset.Icc (m : ℕ) (s : ℕ), (1 - 1 / (k : ℝ)) from
    Finset.prod_bij (fun k _ ↦ (k : ℕ)) (fun _ hk ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩) (fun _ _ _ _ h ↦ PNat.coe_injective h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (by omega) (hm.trans (Finset.mem_Icc.mp hk).1)⟩,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)]
  suffices hnat : ∀ n : ℕ, (m : ℕ) ≤ n →
      ∏ k ∈ Finset.Icc (m : ℕ) n, (1 - 1 / (k : ℝ)) = ((m : ℝ) - 1) / (n : ℝ) from
    hnat (s : ℕ) hs_le
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < (m : ℕ))
    rw [Finset.Icc_self, Finset.prod_singleton]; field_simp
  | succ k hmk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show Finset.Icc (m : ℕ) (k + 1) = insert (k + 1) (Finset.Icc (m : ℕ) k) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih]
    push_cast; field_simp; ring

private lemma invSumOp_prod_inv_eq_zero (C : ℝ) (u : Subset .inf) :
    invSumOp C (fun w : Subset .inf ↦ ∏ j ∈ w, (1 / (j.1 : ℝ))) u = 0 := by
  let γ : Subset .inf → ℝ := fun w ↦ ∏ j ∈ w, (1 / (j.1 : ℝ))
  have hcm : IsCompletelyMonotone γ :=
    (isNullCompletelyMonotone_prod_inv (d := .inf)).isCompletelyMonotone
  let m : ℕ+ := (maxIdx u + 1).succPNat
  have hm2 : 2 ≤ (m : ℕ) := by simp only [m, Nat.succPNat_coe]; omega
  have hs_top : Filter.Tendsto (fun s : ℕ+ ↦ (s : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ let ⟨n, hn⟩ := exists_nat_gt b
      ⟨n.succPNat, fun s hs ↦ hn.le.trans (by exact_mod_cast (show n ≤ (s : ℕ) from
        (show n ≤ (n.succPNat : ℕ) by simp [Nat.succPNat_coe]).trans hs))⟩
  have ht_bound : Filter.Tendsto (fun s : ℕ+ ↦ diffOp (prefixSet .inf (Coord.mkInf s) \ u) γ u)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := (m : ℝ) - 1)).div_atTop
        hs_top).const_mul (∏ j ∈ u, (1 / (j.1 : ℝ))))
      (Filter.Eventually.of_forall fun s ↦ hcm.diffOp_nonneg _ u) ?_
    filter_upwards [Filter.eventually_ge_atTop m] with s hms
    rw [diffOp_prod_of_disjoint _ disjoint_sdiff_self_right]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ ↦ by positivity)
    let I : Subset .inf := (Finset.Icc m s).image Coord.mkInf
    have hI_sub : I ⊆ prefixSet .inf (Coord.mkInf s) \ u := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_sdiff, mem_prefixSet_iff]
      refine ⟨(Finset.mem_Icc.mp hk).2, fun hju ↦ ?_⟩
      have h1 := le_maxIdx_of_mem hju
      have h2 : (m : ℕ) ≤ (k : ℕ) := (Finset.mem_Icc.mp hk).1
      simp only [m, Coord.val_mkInf, Nat.succPNat_coe] at h1 h2; omega
    have h01 : ∀ t : Subset .inf,
        0 ≤ (∏ j ∈ t, (1 - 1 / (j.1 : ℝ))) ∧ (∏ j ∈ t, (1 - 1 / (j.1 : ℝ))) ≤ 1 := fun t ↦
      Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1) (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by simpa using ha.2)⟩)
        ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨sub_nonneg.mpr (div_le_one_of_le₀
          (by exact_mod_cast (one_le : (1 : ℕ+) ≤ j.1)) (by positivity)),
          sub_le_self _ (by positivity)⟩
    calc ∏ j ∈ prefixSet .inf (Coord.mkInf s) \ u, (1 - 1 / (j.1 : ℝ))
        ≤ ∏ j ∈ I, (1 - 1 / (j.1 : ℝ)) := by
          rw [← Finset.prod_sdiff hI_sub]; exact mul_le_of_le_one_left (h01 I).1 (h01 _).2
      _ = ∏ k ∈ Finset.Icc m s, (1 - 1 / (k : ℝ)) :=
          Finset.prod_image fun _ _ _ _ h ↦ by simpa [Coord.val_mkInf] using congrArg Subtype.val h
      _ = ((m : ℝ) - 1) / (s : ℝ) := prod_Icc_pnat_one_sub_inv hm2 hms
  rw [invSumOp_inf, tendsto_nhds_unique (tendsto_diffOp_sdiff_prefixSet hcm u u) ht_bound, mul_zero]

/-- Strict chain $T^\uparrow_{\infty,C}(\mathcal{S}_{\infty,C}) \subsetneq \mathcal{N}_\infty
\subsetneq \mathcal{M}_\infty$ for every $C > 0$. -/
theorem range_sumOp_ssubset_nullCM_ssubset_cm {C : ℝ} (hC : 0 < C) :
    (sumOp C '' {γ : Subset .inf → ℝ | IsSummableWeight C γ} ⊂
      {γ : Subset .inf → ℝ | IsNullCompletelyMonotone γ}) ∧
    ({γ : Subset .inf → ℝ | IsNullCompletelyMonotone γ} ⊂
      {γ : Subset .inf → ℝ | IsCompletelyMonotone γ}) := by
  refine ⟨⟨fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ isNullCompletelyMonotone_sumOp hC hγ, ?_⟩,
    ⟨fun _ hγ ↦ hγ.isCompletelyMonotone, fun hsup ↦ not_isNullCompletelyMonotone_const_inf
      one_pos (hsup (isCompletelyMonotone_const zero_le_one))⟩⟩
  intro hsup
  let γ : Subset .inf → ℝ := fun w ↦ ∏ j ∈ w, (1 / (j.1 : ℝ))
  obtain ⟨η, hη, heq⟩ := hsup (isNullCompletelyMonotone_prod_inv (d := .inf))
  have hη_zero : η = 0 := by
    rw [← invSumOp_sumOp_inf hC hη, heq]; ext u; exact invSumOp_prod_inv_eq_zero C u
  have h0 := congrFun heq ∅
  rw [hη_zero, sumOp_zero, Pi.zero_apply] at h0
  linarith [show γ ∅ = 1 by simp [γ]]

private lemma isFiniteSumCM_subset_isSigmaContCM :
    {γ : Subset .inf → ℝ | IsFiniteSumCM γ} ⊆ {γ : Subset .inf → ℝ | IsSigmaContCM γ} := by
  intro γ hγ
  have hcm := hγ.isCompletelyMonotone
  have hS : IsSummableWeight 1 γ :=
    isSummableWeight_one_iff_summable.mpr ⟨hcm.isWeight, hγ.summable⟩
  refine isSigmaContCM_iff.mpr ⟨hcm, fun u ↦ ?_⟩
  let B : ℕ+ → ℝ := fun r ↦
    ∑' z : Subset .inf, if z ∈ (prefixSet .inf (Coord.mkInf r)).powerset then 0 else γ z
  have hB_lim : Filter.Tendsto (fun r : ℕ+ ↦ γ u - B r) Filter.atTop (nhds (γ u)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := γ u)).sub (tendsto_tail_prefixSet_zero hS)
  have hL_bounds : ∀ᶠ r in Filter.atTop,
      γ u - B r ≤ (Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u) ∧
      (Filter.limUnder Filter.atTop fun s : ℕ+ ↦
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u) ≤ γ u := by
    filter_upwards [Filter.eventually_ge_atTop (maxIdx u).succPNat] with r hr
    have hur := subset_prefixSet_of_succPNat_le hr
    have hdiff_le : ∀ s : ℕ+, γ u - B r ≤
        diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) γ u := fun s ↦ by
      set S := (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)).powerset
      have hsub : γ u - diffOp (prefixSet .inf (Coord.mkInf s) \
          prefixSet .inf (Coord.mkInf r)) γ u ≤ ∑ w ∈ S.erase ∅, γ (u ∪ w) := by
        rw [diffOp_apply, ← Finset.add_sum_erase S (fun w ↦ (-1 : ℝ) ^ w.card * γ (u ∪ w))
          (Finset.mem_powerset.mpr (Finset.empty_subset _))]
        simp only [Finset.card_empty, pow_zero, one_mul, Finset.union_empty, sub_add_cancel_left,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hle1 : -((-1 : ℝ) ^ w.card) ≤ 1 := by
          rcases neg_one_pow_eq_or ℝ w.card with h | h <;> rw [h] <;> norm_num
        simpa [neg_mul] using mul_le_mul_of_nonneg_right hle1 (hcm.nonneg (u ∪ w))
      linarith [sum_union_erase_empty_le_tail hS (s := s) hur]
    have hL_tend := tendsto_diffOp_sdiff_prefixSet hcm u (prefixSet .inf (Coord.mkInf r))
    exact ⟨ge_of_tendsto' hL_tend hdiff_le,
      le_of_tendsto' hL_tend fun s ↦ (diffOp_sdiff_prefixSet_mem_Icc hcm u _ s).2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hB_lim tendsto_const_nhds
    (hL_bounds.mono fun _ h ↦ h.1) (hL_bounds.mono fun _ h ↦ h.2)

private lemma two_pow_ge_cube {n : ℕ} (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkk : 10 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have h3 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
    linarith [show 2 * k ^ 3 ≤ 2 * 2 ^ k by omega, show 2 ^ (k + 1) = 2 * 2 ^ k by ring]

/-- Strict inclusion $\mathcal{P}_\infty \subsetneq T^\uparrow_{\infty,C}(\mathcal{S}_{\infty,C})$
for every $C > 0$. -/
theorem isFiniteSumCM_ssubset_range_sumOp {C : ℝ} (hC : 0 < C) :
    {γ : Subset .inf → ℝ | IsFiniteSumCM γ} ⊂
      sumOp C '' {γ : Subset .inf → ℝ | IsSummableWeight C γ} := by
  classical
  refine ⟨isFiniteSumCM_subset_isSigmaContCM.trans (isSigmaContCM_subset_range_sumOp hC), ?_⟩
  intro hsup
  let η : Subset .inf → ℝ := fun u ↦
    if ∃ s : ℕ+, u = prefixSet .inf (Coord.mkInf s) then 1 / ((u.card : ℝ) ^ 2) else 0
  have hη_pref : ∀ s : ℕ+, η (prefixSet .inf (Coord.mkInf s)) = 1 / ((s : ℝ) ^ 2) := fun s ↦ by
    have hex : ∃ t : ℕ+, prefixSet .inf (Coord.mkInf s) = prefixSet .inf (Coord.mkInf t) := ⟨s, rfl⟩
    simp [η, hex]
  have hη_nonneg : IsWeight η := isWeight_iff.mpr fun u ↦ by
    dsimp only [η]; split_ifs <;> positivity
  have hη_sum : Summable η := by
    have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hp := (summable_nat_add_iff 1).mpr
        ((Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num))
      refine hp.congr fun n ↦ ?_
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast, one_div]
    have hpnat : Summable fun s : ℕ+ ↦ (1 : ℝ) / ((s : ℝ) ^ 2) :=
      (Equiv.pnatEquivNat.summable_iff.mpr hnat).congr fun s ↦ by
        have hs : ((s.natPred : ℝ) + 1) = (s : ℝ) := by exact_mod_cast PNat.natPred_add_one s
        simp [Equiv.pnatEquivNat, hs]
    let f : ℕ+ → Subset .inf := fun s ↦ prefixSet .inf (Coord.mkInf s)
    have hf_inj : Function.Injective f := fun s t hst ↦ by
      have hc := congrArg Finset.card hst
      simp only [f, card_prefixSet, Coord.val_mkInf] at hc; exact PNat.coe_injective hc
    exact (hf_inj.summable_iff (f := η) fun u hu ↦ by
      have hne : ¬ ∃ s : ℕ+, u = f s := fun ⟨s, hs⟩ ↦ hu ⟨s, hs.symm⟩
      simp [η, f, hne]).mp (hpnat.congr fun s ↦ (hη_pref s).symm)
  have hS1 : IsSummableWeight 1 η := isSummableWeight_one_iff_summable.mpr ⟨hη_nonneg, hη_sum⟩
  have hsum_up : Summable (sumOp 1 η) :=
    (hsup ((range_sumOp_eq_range_sumOp_one hC).symm.subset ⟨η, hS1, rfl⟩)).summable
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' u : Subset .inf, sumOp 1 η u)
  let s : ℕ+ := (max N 10).succPNat
  have hs10 : 10 ≤ (s : ℕ) := by simp only [s, Nat.succPNat_coe]; omega
  have hsN : (∑' u : Subset .inf, sumOp 1 η u) < (s : ℝ) :=
    hN.trans_le (by exact_mod_cast (show N ≤ (s : ℕ) by simp only [s, Nat.succPNat_coe]; omega))
  let P := (prefixSet .inf (Coord.mkInf s)).powerset
  have hbound : (s : ℝ) ≤ ∑ u ∈ P, sumOp 1 η u := by
    have hterm : ∀ u ∈ P, 1 / ((s : ℝ) ^ 2) ≤ sumOp 1 η u := fun u hu ↦ by
      have hge := (hS1.summable_subset u).le_tsum (prefixSet .inf (Coord.mkInf s)) fun v _ ↦ by
        split_ifs <;> [exact mul_nonneg (even_pow_nonneg 1 v.card) (hη_nonneg v); exact le_rfl]
      rw [← sumOp_apply] at hge; simpa [Finset.mem_powerset.mp hu, hη_pref s] using hge
    calc (s : ℝ) = (s : ℝ) ^ 3 / (s : ℝ) ^ 2 := by
          have hs0 : (s : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (2 : ℝ) ^ (s : ℕ) / (s : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast two_pow_ge_cube hs10) (by positivity)
      _ = ∑ _u ∈ P, (1 / ((s : ℝ) ^ 2)) := by
          simp only [P, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, card_prefixSet,
            Coord.val_mkInf]; push_cast; ring
      _ ≤ ∑ u ∈ P, sumOp 1 η u := Finset.sum_le_sum hterm
  linarith [hsum_up.sum_le_tsum P fun u _ ↦ sumOp_nonneg hη_nonneg u]

/-- For $d = \infty$ and $C > 0$, $T^\uparrow_{\infty,C}$ defines a bijection from
$\mathcal{S}_{\infty,C}$ onto $\mathcal{A}_\infty$. -/
theorem sumOp_bijOn_inf {C : ℝ} (hC : 0 < C) :
    Set.BijOn (sumOp (d := .inf) C) {γ | IsSummableWeight C γ} {γ | IsSigmaContCM γ} :=
  Set.BijOn.mk
    (fun _ hγ ↦ (isSigmaContCM_iff_sumOp_invSumOp hC).mpr
      ⟨isCompletelyMonotone_sumOp hC hγ, by rw [invSumOp_sumOp_inf hC hγ]⟩)
    (fun γ₁ h₁ γ₂ h₂ heq ↦ by rw [← invSumOp_sumOp_inf hC h₁, heq, invSumOp_sumOp_inf hC h₂])
    (isSigmaContCM_subset_range_sumOp hC)

/-- For $d = \infty$ and $C > 0$, $T^\downarrow_{\infty,C}$ and $T^\uparrow_{\infty,C}$ are
two-sided inverses between $\mathcal{S}_{\infty,C}$ and $\mathcal{A}_\infty$. -/
theorem sumOp_invOn_inf {C : ℝ} (hC : 0 < C) :
    Set.InvOn (invSumOp (d := .inf) C) (sumOp (d := .inf) C)
      {γ | IsSummableWeight C γ} {γ | IsSigmaContCM γ} :=
  ⟨fun _ hγ ↦ invSumOp_sumOp_inf hC hγ, fun _ hγ ↦ ((isSigmaContCM_iff_sumOp_invSumOp hC).mp hγ).2⟩

/-- For $d = \infty$ and $C > 0$, $T^\downarrow_{\infty,C}(\mathcal{M}_\infty) =
\mathcal{S}_{\infty,C}$. -/
theorem invSumOp_range_inf {C : ℝ} (hC : 0 < C) :
    invSumOp (d := .inf) C '' {γ | IsCompletelyMonotone γ} = {γ | IsSummableWeight C γ} := by
  ext γ; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hη, heq⟩ ↦ heq ▸ (invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hη).1,
    fun hγ ↦ ⟨sumOp C γ, isCompletelyMonotone_sumOp hC hγ, invSumOp_sumOp_inf hC hγ⟩⟩

/-- Pointwise inequality $(T^\uparrow_{\infty,C} \circ T^\downarrow_{\infty,C}) \gamma \le \gamma$
for every $C > 0$ and $\gamma \in \mathcal{M}_\infty$. -/
theorem sumOp_invSumOp_le_inf {C : ℝ} (hC : 0 < C) {γ : Subset .inf → ℝ}
    (hγ : IsCompletelyMonotone γ) : sumOp C (invSumOp C γ) ≤ γ :=
  (invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hγ).2.2

/-- Equality $(T^\uparrow_{\infty,C} \circ T^\downarrow_{\infty,C}) \gamma = \gamma \iff
\gamma \in \mathcal{A}_\infty$ for every $C > 0$ and $\gamma \in \mathcal{M}_\infty$. -/
theorem sumOp_invSumOp_eq_iff_inf {C : ℝ} (hC : 0 < C) {γ : Subset .inf → ℝ}
    (hγ : IsCompletelyMonotone γ) : sumOp C (invSumOp C γ) = γ ↔ IsSigmaContCM γ := by
  rw [isSigmaContCM_iff_sumOp_invSumOp hC]
  exact ⟨fun heq ↦ ⟨hγ, heq⟩, fun h ↦ h.2⟩

/-- Strict inclusion $\mathcal{P}_\infty \subsetneq \mathcal{A}_\infty$. -/
theorem isFiniteSumCM_ssubset_isSigmaContCM :
    {γ : Subset .inf → ℝ | IsFiniteSumCM γ} ⊂ {γ : Subset .inf → ℝ | IsSigmaContCM γ} := by
  rw [← (sumOp_bijOn_inf zero_lt_one).image_eq]
  exact isFiniteSumCM_ssubset_range_sumOp zero_lt_one

/-! ### Power Summability Transfer -/

private lemma finset_sum_rpow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow ha0 (Finset.sum_nonneg hs0) hp0.le hp1).trans
      (add_le_add le_rfl (ih hs0))

private lemma tsum_rpow_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hsum : Summable f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hp_sum : Summable fun i ↦ f i ^ p) :
    (∑' i, f i) ^ p ≤ ∑' i, f i ^ p :=
  le_of_tendsto (((Real.continuous_rpow_const hp0.le).tendsto _).comp hsum.hasSum)
    (Filter.Eventually.of_forall fun s ↦ (finset_sum_rpow_le s (fun i _ ↦ hf i) hp0 hp1).trans
      (hp_sum.sum_le_tsum s fun i _ ↦ Real.rpow_nonneg (hf i) p))

/-- First power-summability transfer: summability of $(T^\uparrow_{\infty,C} \gamma)^{1/\tau}$
implies $\gamma^{1/\tau} \in \mathcal{S}_{\infty, C^{1/\tau}}$ for any $\tau > 0$. -/
theorem isSummableWeight_rpow_of_summable_sumOp {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    {γ : Subset .inf → ℝ} (hγ : IsSummableWeight C γ)
    (hsum : Summable fun u ↦ sumOp C γ u ^ (1 / τ)) :
    IsSummableWeight (C ^ (1 / τ)) fun u ↦ γ u ^ (1 / τ) := by
  refine isSummableWeight_iff.mpr ⟨hγ.isWeight.rpow (1 / τ), Summable.of_nonneg_of_le
    (fun u ↦ mul_nonneg (even_pow_nonneg _ u.card) (Real.rpow_nonneg (hγ.nonneg u) _))
    (fun u ↦ ?_) hsum⟩
  rw [show (C ^ (1 / τ)) ^ (2 * u.card) * γ u ^ (1 / τ) = (C ^ (2 * u.card) * γ u) ^ (1 / τ) by
    rw [Real.mul_rpow (even_pow_nonneg C u.card) (hγ.nonneg u), ← Real.rpow_natCast C,
      ← Real.rpow_natCast (C ^ (1 / τ)), ← Real.rpow_mul hC.le, ← Real.rpow_mul hC.le,
      mul_comm (1 / τ)]]
  exact Real.rpow_le_rpow (mul_nonneg (even_pow_nonneg C u.card) (hγ.nonneg u))
    (sumOp_ge_self hγ u) (one_div_pos.mpr hτ).le

/-- Second power-summability transfer: for $\tau \ge 1$, $\gamma^{1/\tau} \in
\mathcal{S}_{\infty, \sqrt{2}\, C^{1/\tau}}$ implies summability of
$(T^\uparrow_{\infty,C} \gamma)^{1/\tau}$. -/
theorem summable_sumOp_rpow_of_isSummableWeight {C τ : ℝ} (hC : 0 < C) (hτ : 1 ≤ τ)
    {γ : Subset .inf → ℝ} (hγ : IsSummableWeight C γ)
    (hrpow : IsSummableWeight (Real.sqrt 2 * C ^ (1 / τ)) fun u ↦ γ u ^ (1 / τ)) :
    Summable fun u ↦ sumOp C γ u ^ (1 / τ) := by
  have hp_pos : 0 < 1 / τ := one_div_pos.mpr (zero_lt_one.trans_le hτ)
  have hp1 : 1 / τ ≤ 1 := div_le_one_of_le₀ hτ (zero_le_one.trans hτ)
  let h : Subset .inf → ℝ := fun v ↦ (C ^ (2 * v.card) * γ v) ^ (1 / τ)
  have hh_nonneg : ∀ v, 0 ≤ h v := fun v ↦
    Real.rpow_nonneg (mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v)) _
  have h2_sum : Summable fun v : Subset .inf ↦ (2 : ℝ) ^ v.card * h v :=
    hrpow.summable.congr fun v ↦ by
      rw [show (Real.sqrt 2 * C ^ (1 / τ)) ^ (2 * v.card) =
          (2 : ℝ) ^ v.card * (C ^ (2 * v.card)) ^ (1 / τ) by
        rw [mul_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt zero_le_two, ← Real.rpow_natCast C,
          ← Real.rpow_natCast (C ^ (1 / τ)), ← Real.rpow_mul hC.le, ← Real.rpow_mul hC.le,
          mul_comm (1 / τ)], mul_assoc, ← Real.mul_rpow (even_pow_nonneg C v.card) (hγ.nonneg v)]
  have hh_sum : Summable h := Summable.of_nonneg_of_le hh_nonneg
    (fun v ↦ by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (hh_nonneg v))
    h2_sum
  have hprod1 : Summable fun p : Subset .inf × Subset .inf ↦ if p.2 ⊆ p.1 then h p.1 else 0 := by
    refine (summable_prod_of_nonneg
      (f := fun p : Subset .inf × Subset .inf ↦ if p.2 ⊆ p.1 then h p.1 else 0)
      fun p ↦ by dsimp only; split_ifs <;> [exact hh_nonneg p.1; exact le_rfl]).mpr
      ⟨fun v ↦ (hasSum_sum_of_ne_finset_zero (s := v.powerset) fun u hu ↦ by
          rw [Finset.mem_powerset] at hu; simp [hu]).summable, h2_sum.congr fun v ↦ ?_⟩
    have htsum : (∑' u : Subset .inf, if u ⊆ v then h v else 0) = ∑ u ∈ v.powerset, h v :=
      (tsum_eq_sum (s := v.powerset) fun u hu ↦ by rw [Finset.mem_powerset] at hu; simp [hu]).trans
        (Finset.sum_congr rfl fun u hu ↦ by rw [Finset.mem_powerset] at hu; simp [hu])
    rw [htsum, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]; push_cast; rfl
  have hprod2 : Summable fun p : Subset .inf × Subset .inf ↦ if p.1 ⊆ p.2 then h p.2 else 0 :=
    ((Equiv.prodComm (Subset .inf) (Subset .inf)).summable_iff.mpr hprod1).congr fun ⟨_, _⟩ ↦ rfl
  have hmaj_sum : Summable fun u : Subset .inf ↦ ∑' v : Subset .inf, if u ⊆ v then h v else 0 :=
    ((summable_prod_of_nonneg
      (f := fun p : Subset .inf × Subset .inf ↦ if p.1 ⊆ p.2 then h p.2 else 0)
      fun p ↦ by dsimp only; split_ifs <;> [exact hh_nonneg p.2; exact le_rfl]).mp hprod2).2
  refine Summable.of_nonneg_of_le (fun u ↦ Real.rpow_nonneg (sumOp_nonneg hγ.isWeight u) _)
    (fun u ↦ ?_) hmaj_sum
  rw [sumOp_apply]
  have hp_sub : Summable fun v : Subset .inf ↦
      (if u ⊆ v then C ^ (2 * v.card) * γ v else 0) ^ (1 / τ) :=
    Summable.of_nonneg_of_le (fun v ↦ Real.rpow_nonneg (by
      split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v); exact le_rfl]) _)
      (fun v ↦ by split_ifs <;> [exact le_rfl;
        (rw [Real.zero_rpow hp_pos.ne']; exact hh_nonneg v)]) hh_sum
  exact (tsum_rpow_le (fun v ↦ by
    split_ifs <;> [exact mul_nonneg (even_pow_nonneg C v.card) (hγ.nonneg v); exact le_rfl])
    (hγ.summable_subset u) hp_pos hp1 hp_sub).trans_eq (tsum_congr fun v ↦ by
      split_ifs <;> [rfl; exact Real.zero_rpow hp_pos.ne'])

end Papers.arxiv_2604_27160
