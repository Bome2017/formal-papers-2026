module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.KirkwoodSalsburgKernel
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Correlation Hierarchy, Single-Site Insertion Formulas, and Dominating Bounds

This module formalizes the rooted conditional partition/Mayer/correlation consistency identities,
multiplicativity and submultiplicativity of $\rho$ and $\xi_\Lambda$, single-site insertion
equations for $Z_{\Lambda \cup \{x\}}$, $M_{\Lambda \cup \{x\}}$, and $\widehat z_\Lambda$, and the
Kirkwood-Salsburg dominating correlation bounds from `arXiv:2606.29404v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».condPartitionFun_zero_zero`, `condMayerSeries_zero_zero`,
  `condCorrelation_diracConfig_zero`, `condCorrelation_zero_left`, `absCorrSeries_zero_left`:
  consistency and normalization identities.
* `Papers.«arxiv-2606.29404».absCorrSeries_add_left_le`, `condCorrelation_add_left`,
  `absCorrSeries_insert_diracConfig_le`, `effectiveActivity_insert_eq_tsum`,
  `effectiveActivity_insert_eq`, `condCorrelation_ks_eq`,
  `absCorrSeries_diracConfig_le_tsum_ksKernel`: effective-activity insertion identities and
  Kirkwood-Salsburg correlation bounds.
* `Papers.«arxiv-2606.29404».poissonEvalENNReal_boltzmannFactor_insert_le`,
  `volPartitionFun_insert`, `poissonEvalENNReal_ursellFun_insert_diff_le`,
  `poissonEval_ursellFun_insert_diff_eq_tsum`, `poissonEval_ursellFun_insert_diff`: single-site
  partition-function and Mayer-series bounds.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 4.2--4.3 and Subsections 5.1--5.3.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### Effective-Activity Induction and Dominating Correlation Bounds -/

private def fin2PairEquiv (α : Type*) : α × α ≃ (Fin 2 → α) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun ks := (ks 0, ks 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv ks := by funext i; fin_cases i <;> rfl

private lemma enorm_restrictActivity {X : Type*} (Λ : Set X) (z : X → ℂ) :
    (fun y ↦ ‖restrictActivity Λ z y‖ₑ) = restrictActivity Λ fun y ↦ ‖z y‖ₑ := by
  ext y; by_cases hy : y ∈ Λ <;> simp [hy]

private lemma restrictActivity_insert_eq_add {X M : Type*} [AddZeroClass M] {Λ : Set X} {x : X}
    (hx : x ∉ Λ) (w : X → M) :
    restrictActivity (insert x Λ) w = restrictActivity {x} w + restrictActivity Λ w := by
  ext y; simp only [Pi.add_apply]
  by_cases hyx : y = x
  · subst hyx; simp [hx]
  · by_cases hyΛ : y ∈ Λ <;> simp [hyx, hyΛ]

private lemma enorm_restrictActivity_insert_add {X : Type*} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (z : X → ℂ) :
    (fun y ↦ ‖restrictActivity {x} z y‖ₑ + ‖restrictActivity Λ z y‖ₑ) =
      restrictActivity (insert x Λ) fun y ↦ ‖z y‖ₑ := by
  rw [restrictActivity_insert_eq_add hx, ← enorm_restrictActivity, ← enorm_restrictActivity]; rfl

private lemma configPow_nsmul_diracConfig {X M : Type*} [CommMonoid M] (w : X → M) (m : ℕ)
    (x : X) : configPow w (m • diracConfig x) = w x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, configPow_add, configPow_diracConfig, ih, pow_succ]

private lemma configFactorial_nsmul_diracConfig {X : Type*} (m : ℕ) (x : X) :
    configFactorial (m • diracConfig x) = m.factorial := by
  rw [configFactorial_def, diracConfig_def, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.prod_single_index (by simp)]

private lemma enorm_configPow {X : Type*} (z : X → ℂ) (k : X →₀ ℕ) :
    ‖configPow z k‖ₑ = configPow (fun x ↦ ‖z x‖ₑ) k := by
  classical
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  induction k.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, eNorm_pow, ih]

private lemma configPow_restrictActivity_eq_of_isSupportedOn {X M : Type*} [CommMonoidWithZero M]
    {Λ : Set X} {n : X →₀ ℕ} (hn : IsSupportedOn n Λ) (w : X → M) :
    configPow (restrictActivity Λ w) n = configPow w n := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun y hy ↦ by
    rw [restrictActivity_of_mem w (isSupportedOn_iff.mp hn y (Finsupp.mem_support_iff.mp hy))]

private lemma configPow_restrictActivity_eq_zero_of_not_isSupportedOn {X M : Type*}
    [CommMonoidWithZero M] {Λ : Set X} {n : X →₀ ℕ} (hn : ¬ IsSupportedOn n Λ) (w : X → M) :
    configPow (restrictActivity Λ w) n = 0 := by
  rw [isSupportedOn_iff] at hn; push Not at hn; rcases hn with ⟨y, hny, hyΛ⟩
  rw [configPow_def, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hny)
    (by rw [restrictActivity_of_notMem w hyΛ, zero_pow hny])

private lemma tsum_eq_tsum_nsmul_diracConfig {X M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (x : X) {f : (X →₀ ℕ) → M} (hf : ∀ n, ¬ IsSupportedOn n {x} → f n = 0) :
    ∑' n : X →₀ ℕ, f n = ∑' m : ℕ, f (m • diracConfig x) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ m.1 • diracConfig x)
    (fun _ _ heq ↦ Subtype.ext (by simpa using congrArg (fun g : X →₀ ℕ ↦ g x) heq)) ?_
    fun _ ↦ rfl
  intro n hn; simp only [Function.mem_support] at hn
  have hsup : IsSupportedOn n {x} := by by_contra h; exact hn (hf n h)
  have heq : n x • diracConfig x = n := by
    ext y; by_cases hy : y = x
    · subst hy; simp
    · rw [Finsupp.smul_apply, smul_eq_mul, diracConfig_apply_of_ne (Ne.symm hy), mul_zero]
      by_contra hny; exact hy (isSupportedOn_iff.mp hsup y (Ne.symm hny))
  exact ⟨⟨n x, by simp only [Function.mem_support]; rwa [heq]⟩, heq⟩

private lemma poissonEvalENNReal_restrictActivity_singleton {X : Type*} (x : X) (w : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal (restrictActivity {x} w) g =
      ∑' m : ℕ, w x ^ m / (m.factorial : ℝ≥0∞) * g (m • diracConfig x) := by
  rw [poissonEvalENNReal_def, tsum_eq_tsum_nsmul_diracConfig x (fun n h ↦ by
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn h, ENNReal.zero_div, zero_mul])]
  exact tsum_congr fun m ↦ by
    rw [configPow_nsmul_diracConfig, configFactorial_nsmul_diracConfig,
      restrictActivity_of_mem w (Set.mem_singleton x)]

private lemma poissonEval_restrictActivity_singleton {X : Type*} (x : X) (z : X → ℂ)
    (g : (X →₀ ℕ) → ℂ) :
    poissonEval (restrictActivity {x} z) g =
      ∑' m : ℕ, z x ^ m / (m.factorial : ℂ) * g (m • diracConfig x) := by
  rw [poissonEval_def, tsum_eq_tsum_nsmul_diracConfig x (fun n h ↦ by
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn h, zero_div, zero_mul])]
  exact tsum_congr fun m ↦ by
    rw [configPow_nsmul_diracConfig, configFactorial_nsmul_diracConfig,
      restrictActivity_of_mem z (Set.mem_singleton x)]

private lemma poissonEvalENNReal_mono' {X : Type*} {w : X → ℝ≥0∞} {g₁ g₂ : (X →₀ ℕ) → ℝ≥0∞}
    (hg : ∀ n, g₁ n ≤ g₂ n) : poissonEvalENNReal w g₁ ≤ poissonEvalENNReal w g₂ := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def]
  exact tsum_le_tsum fun n ↦ mul_le_mul_right (hg n) _

private lemma poissonEvalENNReal_const_mul {X : Type*} (w : X → ℝ≥0∞) (c : ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal w (fun n ↦ c * g n) = c * poissonEvalENNReal w g := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

private lemma poissonEval_const_mul {X : Type*} (z : X → ℂ) (c : ℂ) (g : (X →₀ ℕ) → ℂ) :
    poissonEval z (fun n ↦ c * g n) = c * poissonEval z g := by
  rw [poissonEval_def, poissonEval_def, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

private lemma poissonEvalENNReal_enorm_poissonConv_le {X : Type*} (w : X → ℝ≥0∞)
    (g h : (X →₀ ℕ) → ℂ) :
    poissonEvalENNReal w (fun n ↦ ‖poissonConv g h n‖ₑ) ≤
      poissonEvalENNReal w (fun n ↦ ‖g n‖ₑ) * poissonEvalENNReal w (fun n ↦ ‖h n‖ₑ) := by
  rw [← poissonEvalENNReal_poissonConv]
  refine poissonEvalENNReal_mono' fun n ↦ ?_
  rw [poissonConv_apply, poissonConv_apply]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ ↦ ?_)
  rw [eNorm_mul, eNorm_mul, show ‖(multiChoose n kl.1 : ℂ)‖ₑ = (multiChoose n kl.1 : ℝ≥0∞) by
    simp [eNorm_eq_nnNorm]]

private lemma poissonEvalENNReal_enorm_poissonConvPow_le {X : Type*} (w : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℂ) (m : ℕ) :
    poissonEvalENNReal w (fun n ↦ ‖poissonConvPow g m n‖ₑ) ≤
      (poissonEvalENNReal w (fun n ↦ ‖g n‖ₑ)) ^ m := by
  induction m with
  | zero =>
    rw [poissonConvPow_zero, pow_zero, poissonEvalENNReal_def,
      tsum_eq_single (0 : X →₀ ℕ) (fun _ hn ↦ by simp [convOne_of_ne_zero hn])]; simp
  | succ m ih =>
    rw [poissonConvPow_succ, pow_succ]
    exact (poissonEvalENNReal_enorm_poissonConv_le w _ _).trans (mul_le_mul_left ih _)

private lemma poissonEval_poissonConvPow {X : Type*} {z : X → ℂ} {g : (X →₀ ℕ) → ℂ}
    (hg : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun n ↦ ‖g n‖ₑ) < ⊤) (m : ℕ) :
    poissonEval z (poissonConvPow g m) = (poissonEval z g) ^ m := by
  induction m with
  | zero =>
    rw [poissonConvPow_zero, pow_zero, poissonEval_def,
      tsum_eq_single (0 : X →₀ ℕ) (fun _ hn ↦ by simp [convOne_of_ne_zero hn])]; simp
  | succ m ih =>
    rw [poissonConvPow_succ, poissonEval_poissonConv
      (lt_of_le_of_lt (poissonEvalENNReal_enorm_poissonConvPow_le _ g m) (ENNReal.pow_lt_top hg))
      hg, ih, pow_succ]

private lemma shiftDeriv_diracConfig_boltzmannFactor {X : Type*} (V : Potential X) (x : X) :
    shiftDeriv (diracConfig x) (boltzmannFactor V) =
      poissonConv (boltzmannFactor V) (fun k ↦ convBoltzmann V (diracConfig x) k 0) := by
  rw [show (fun k ↦ convBoltzmann V (diracConfig x) k 0) =
        poissonConv (convInv (boltzmannFactor V))
          (shiftDeriv (diracConfig x) (boltzmannFactor V)) from funext fun k ↦ by
      rw [convBoltzmann_apply, show (fun r ↦ condBoltzmann V r 0) = boltzmannFactor V from
        funext fun r ↦ (boltzmannFactor_def V r).symm],
    ← poissonConv_assoc, poissonConv_convInv_self (boltzmannFactor_zero V), convOne_poissonConv]

private lemma poissonEval_convBoltzmann_diracConfig_zero {X : Type*} (V : Potential X) (z : X → ℂ)
    (Λ : Set X) (x : X) :
    poissonEval (restrictActivity Λ z) (fun l ↦ convBoltzmann V (diracConfig x) l 0) =
      volCorrelation V x z Λ := by
  rw [volCorrelation_def, correlation_def]; congr 1; ext l
  exact convBoltzmann_diracConfig_zero V x l

private lemma poissonEvalENNReal_convBoltzmann_lt_top {X : Type*} {V : Potential X} {z : X → ℂ}
    {Λ : Set X} {x : X} (hzx : z x ≠ 0) (hξ : absCorrSeries V z Λ (diracConfig x) 0 < ⊤) :
    poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ)
      (fun k ↦ ‖convBoltzmann V (diracConfig x) k 0‖ₑ) < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [absCorrSeries_def, configPow_diracConfig, htop,
    ENNReal.mul_top (eNorm_ne_zero.mpr hzx)] at hξ
  exact lt_irrefl ⊤ hξ

private lemma norm_effectiveActivity_lt_one {X : Type*} {V : Potential X} {z : X → ℂ} {Λ : Set X}
    {x : X} (hlt : absCorrSeries V z Λ (diracConfig x) 0 < 1) :
    ‖effectiveActivity V z Λ x‖ < 1 := by
  rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one, ofReal_norm,
    effectiveActivity_def, eNorm_mul, volCorrelation_def, correlation_def]
  refine lt_of_le_of_lt (mul_le_mul_right (norm_poissonEval_le _ _) _) ?_
  rw [enorm_restrictActivity,
    show (fun n ↦ ‖shiftDeriv (diracConfig x) (ursellFun V) n‖ₑ) =
      fun n ↦ ‖convBoltzmann V (diracConfig x) n 0‖ₑ from
        funext fun n ↦ by rw [convBoltzmann_diracConfig_zero],
    ← configPow_diracConfig (fun y ↦ ‖z y‖ₑ) x, ← absCorrSeries_def]
  exact hlt

/-- Consistency $Z(0, z \mid 0) = Z(z)$. -/
@[simp]
theorem condPartitionFun_zero_zero {X : Type*} (V : Potential X) (z : X → ℂ) :
    condPartitionFun V 0 z 0 = partitionFun V z := by
  rw [condPartitionFun_def, partitionFun_def, shiftDeriv_zero]
  congr 1; ext k; exact (boltzmannFactor_def V k).symm

/-- Consistency $M(0, z \mid 0) = M(z)$. -/
@[simp]
theorem condMayerSeries_zero_zero {X : Type*} (V : Potential X) (z : X → ℂ) :
    condMayerSeries V 0 z 0 = mayerSeries V z := by
  rw [condMayerSeries_def, mayerSeries_def, shiftDeriv_zero]
  congr 1; ext k; exact (ursellFun_def V k).symm

/-- Consistency $\rho(\delta_x, z \mid 0) = \rho(x, z)$. -/
@[simp]
theorem condCorrelation_diracConfig_zero {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) :
    condCorrelation V (diracConfig x) z 0 = correlation V x z := by
  rw [condCorrelation_def, correlation_def]; congr 1; ext k
  exact convBoltzmann_diracConfig_zero V x k

/-- Normalization $\rho(0, z \mid \mathbf b) = 1$. -/
@[simp]
theorem condCorrelation_zero_left {X : Type*} (V : Potential X) (z : X → ℂ) (b : X →₀ ℕ) :
    condCorrelation V 0 z b = 1 := by
  rw [condCorrelation_def]; simp_rw [convBoltzmann_zero_left]
  rw [poissonEval_def, tsum_eq_single (0 : X →₀ ℕ) (fun _ hn ↦ by simp [convOne_of_ne_zero hn])]
  simp

/-- Normalization $\xi_\Lambda(0 \mid \mathbf b) = 1$. -/
@[simp]
theorem absCorrSeries_zero_left {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (b : X →₀ ℕ) :
    absCorrSeries V z Λ 0 b = 1 := by
  rw [absCorrSeries_def, configPow_zero, one_mul]; simp_rw [convBoltzmann_zero_left]
  rw [poissonEvalENNReal_def,
    tsum_eq_single (0 : X →₀ ℕ) (fun _ hn ↦ by simp [convOne_of_ne_zero hn])]; simp

/-- Submultiplicativity $\xi_\Lambda(\mathbf m + \mathbf n \mid \mathbf b) \le
\xi_\Lambda(\mathbf m \mid \mathbf n + \mathbf b) \, \xi_\Lambda(\mathbf n \mid \mathbf b)$. -/
theorem absCorrSeries_add_left_le {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (m n b : X →₀ ℕ) :
    absCorrSeries V z Λ (m + n) b ≤
      absCorrSeries V z Λ m (n + b) * absCorrSeries V z Λ n b := by
  rw [absCorrSeries_def, absCorrSeries_def, absCorrSeries_def, configPow_add]
  simp_rw [convBoltzmann_add_left]
  exact (mul_le_mul_right (poissonEvalENNReal_enorm_poissonConv_le _ _ _) _).trans
    (le_of_eq (by ring))

/-- Conditional multiplicativity $\rho(\mathbf m + \mathbf n, z \mid \mathbf b) =
\rho(\mathbf m, z \mid \mathbf n + \mathbf b) \, \rho(\mathbf n, z \mid \mathbf b)$. -/
theorem condCorrelation_add_left {X : Type*} (V : Potential X) {z : X → ℂ} {m n b : X →₀ ℕ}
    (hm : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun k ↦ ‖convBoltzmann V m k (n + b)‖ₑ) < ⊤)
    (hn : poissonEvalENNReal (fun x ↦ ‖z x‖ₑ) (fun k ↦ ‖convBoltzmann V n k b‖ₑ) < ⊤) :
    condCorrelation V (m + n) z b = condCorrelation V m z (n + b) * condCorrelation V n z b := by
  rw [condCorrelation_def, condCorrelation_def, condCorrelation_def]
  simp_rw [convBoltzmann_add_left]; exact poissonEval_poissonConv hm hn

/-- Single-site insertion inequality for $\xi_{\Lambda \cup \{x\}}(\delta_x \mid \mathbf b)$. -/
theorem absCorrSeries_insert_diracConfig_le {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (z : X → ℂ) (Λ : Set X) (x : X) (b : X →₀ ℕ) :
    absCorrSeries V z (insert x Λ) (diracConfig x) b ≤
      absCorrSeries V z (Λ \ {x}) (diracConfig x) b *
        ∑' m : ℕ, (absCorrSeries V z (Λ \ {x}) (diracConfig x) b) ^ m := by
  rw [absCorrSeries_def, configPow_diracConfig, ← Set.insert_sdiff_singleton (s := Λ) (a := x),
    restrictActivity_insert_eq_add (Set.notMem_sdiff_of_mem (Set.mem_singleton x)),
    poissonEvalENNReal_add, poissonEvalENNReal_restrictActivity_singleton, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m ↦ ?_
  let w := restrictActivity (Λ \ {x}) fun y ↦ ‖z y‖ₑ
  have hfun : shiftDeriv (m • diracConfig x) (fun k ↦ ‖convBoltzmann V (diracConfig x) k b‖ₑ) =
      fun k ↦ (m.factorial : ℝ≥0∞) *
        ‖poissonConvPow (fun l ↦ convBoltzmann V (diracConfig x) l b) (m + 1) k‖ₑ := by
    ext k
    have hcl := congrFun (hV.shiftDeriv_nsmul_diracConfig_condUrsell (by lia : 1 ≤ m + 1) x b) k
    rw [shiftDeriv_apply, Nat.add_sub_cancel] at hcl
    rw [shiftDeriv_apply, convBoltzmann_diracConfig, ← add_assoc, ← succ_nsmul', hcl, eNorm_mul,
      eNorm_mul, eNorm_pow, eNorm_neg, eNorm_one, one_pow, one_mul,
      show ‖(m.factorial : ℂ)‖ₑ = (m.factorial : ℝ≥0∞) by simp [eNorm_eq_nnNorm]]
  rw [poissonShiftENNReal_apply, hfun, poissonEvalENNReal_const_mul]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (poissonEvalENNReal_enorm_poissonConvPow_le w _ (m + 1)) _) _) _).trans (le_of_eq ?_)
  rw [div_eq_mul_inv,
    show ‖z x‖ₑ * (‖z x‖ₑ ^ m * (m.factorial : ℝ≥0∞)⁻¹ * ((m.factorial : ℝ≥0∞) *
      poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V (diracConfig x) l b‖ₑ) ^ (m + 1))) =
      ‖z x‖ₑ ^ (m + 1) * ((m.factorial : ℝ≥0∞)⁻¹ * (m.factorial : ℝ≥0∞)) *
      poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V (diracConfig x) l b‖ₑ) ^ (m + 1) by
        rw [pow_succ]; ring,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (ENNReal.natCast_ne_top _), mul_one, ← mul_pow, pow_succ',
    absCorrSeries_def, configPow_diracConfig]

/-- Geometric series identity for $z(x) \rho_{\Lambda \cup \{x\}}(x, z)$. -/
theorem effectiveActivity_insert_eq_tsum {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    {z : X → ℂ} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (hlt : absCorrSeries V z Λ (diracConfig x) 0 < 1) :
    z x * volCorrelation V x z (insert x Λ) =
      effectiveActivity V z Λ x * ∑' m : ℕ, (-effectiveActivity V z Λ x) ^ m := by
  by_cases hzx : z x = 0
  · simp [effectiveActivity_def, hzx]
  have hxi_lt : absCorrSeries V z (insert x Λ) (diracConfig x) 0 < ⊤ :=
    lt_of_le_of_lt (absCorrSeries_insert_diracConfig_le hV z Λ x 0) (by
      rw [Set.sdiff_singleton_eq_self hx, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (hlt.trans ENNReal.one_lt_top)
        (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)))
  have hadd_lt : poissonEvalENNReal
      (fun y ↦ ‖restrictActivity {x} z y‖ₑ + ‖restrictActivity Λ z y‖ₑ)
      (fun k ↦ ‖shiftDeriv (diracConfig x) (ursellFun V) k‖ₑ) < ⊤ := by
    rw [enorm_restrictActivity_insert_add hx,
      show (fun k ↦ ‖shiftDeriv (diracConfig x) (ursellFun V) k‖ₑ) =
        fun k ↦ ‖convBoltzmann V (diracConfig x) k 0‖ₑ from
          funext fun k ↦ by rw [convBoltzmann_diracConfig_zero]]
    exact poissonEvalENNReal_convBoltzmann_lt_top hzx hxi_lt
  rw [volCorrelation_def, correlation_def, restrictActivity_insert_eq_add hx,
    poissonEval_add hadd_lt, poissonEval_restrictActivity_singleton, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hshift : shiftDeriv (m • diracConfig x) (shiftDeriv (diracConfig x) (ursellFun V)) =
      fun k ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) *
        poissonConvPow (fun l ↦ convBoltzmann V (diracConfig x) l 0) (m + 1) k := by
    ext k
    have hcl := congrFun (hV.shiftDeriv_nsmul_diracConfig_condUrsell (by lia : 1 ≤ m + 1) x 0) k
    rw [shiftDeriv_apply, Nat.add_sub_cancel] at hcl
    rw [shiftDeriv_apply, shiftDeriv_apply, ursellFun_def, ← add_assoc, ← succ_nsmul']; exact hcl
  rw [poissonShift_apply, hshift, poissonEval_const_mul,
    poissonEval_poissonConvPow (by
      rw [enorm_restrictActivity]
      exact poissonEvalENNReal_convBoltzmann_lt_top hzx (hlt.trans ENNReal.one_lt_top)) (m + 1),
    poissonEval_convBoltzmann_diracConfig_zero, effectiveActivity_def]
  have hfac0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac0]; ring

/-- Closed-form single-site effective-activity update
$z(x) \rho_{\Lambda \cup \{x\}}(x, z) = \widehat z_\Lambda(x, z) / (1 +
\widehat z_\Lambda(x, z))$. -/
theorem effectiveActivity_insert_eq {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    {z : X → ℂ} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (hlt : absCorrSeries V z Λ (diracConfig x) 0 < 1) :
    z x * volCorrelation V x z (insert x Λ) =
      effectiveActivity V z Λ x / (1 + effectiveActivity V z Λ x) := by
  rw [effectiveActivity_insert_eq_tsum hV hx hlt,
    tsum_geometric_of_norm_lt_one (by rw [norm_neg]; exact norm_effectiveActivity_lt_one hlt),
    sub_neg_eq_add, div_eq_mul_inv]

/-- Kirkwood-Salsburg correlation equation for $\rho(\mathbf m + \mathbf n, z \mid \mathbf b)$. -/
theorem condCorrelation_ks_eq {X : Type*} (V : Potential X) {z : X → ℂ} {m n b : X →₀ ℕ}
    (h : ∑' ks : Fin 2 → (X →₀ ℕ),
      (∏ l : Fin 2, configPow (fun x ↦ ‖z x‖ₑ) (ks l) / (configFactorial (ks l) : ℝ≥0∞)) *
        ‖ksKernel V m (ks 0) (n + b) * convBoltzmann V (n + ks 0) (ks 1) b‖ₑ < ⊤) :
    condCorrelation V (m + n) z b =
      poissonEval z (fun k ↦ ksKernel V m k (n + b) * condCorrelation V (n + k) z b) := by
  rw [condCorrelation_def,
    show (fun l ↦ convBoltzmann V (m + n) l b) = genPoissonConv (fun ks : Fin 2 → (X →₀ ℕ) ↦
      ksKernel V m (ks 0) (n + b) * convBoltzmann V (n + ks 0) (ks 1) b) from
      funext fun l ↦ convBoltzmann_eq_genPoissonConv_ksKernel V m n l b,
    poissonEval_genPoissonConv h]
  let e := fin2PairEquiv (X →₀ ℕ)
  have hsum_ks : Summable (fun ks : Fin 2 → (X →₀ ℕ) ↦
      (∏ l : Fin 2, configPow z (ks l) / (configFactorial (ks l) : ℂ)) *
        (ksKernel V m (ks 0) (n + b) * convBoltzmann V (n + ks 0) (ks 1) b)) := by
    refine Summable.of_eNorm ?_
    have hterm : ∀ k : X →₀ ℕ, ‖configPow z k / (configFactorial k : ℂ)‖ₑ =
        configPow (fun x ↦ ‖z x‖ₑ) k / (configFactorial k : ℝ≥0∞) := fun k ↦ by
      rw [div_eq_mul_inv, eNorm_mul, eNorm_inv (Nat.cast_ne_zero.mpr (configFactorial_ne_zero k)),
        show ‖(configFactorial k : ℂ)‖ₑ = (configFactorial k : ℝ≥0∞) by simp [eNorm_eq_nnNorm],
        ← div_eq_mul_inv, enorm_configPow]
    simpa only [eNorm_mul, Fin.prod_univ_two, hterm] using h.ne
  have hprod : Summable (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦
      (∏ l : Fin 2, configPow z (e p l) / (configFactorial (e p l) : ℂ)) *
        (ksKernel V m (e p 0) (n + b) * convBoltzmann V (n + e p 0) (e p 1) b)) :=
    e.summable_iff.mpr hsum_ks
  rw [← e.tsum_eq (fun ks : Fin 2 → (X →₀ ℕ) ↦
      (∏ l : Fin 2, configPow z (ks l) / (configFactorial (ks l) : ℂ)) *
        (ksKernel V m (ks 0) (n + b) * convBoltzmann V (n + ks 0) (ks 1) b)),
    hprod.tsum_prod, poissonEval_def]
  refine tsum_congr fun k ↦ ?_
  simp only [e, fin2PairEquiv, Equiv.coe_fn_mk, Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, condCorrelation_def, poissonEval_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Kirkwood-Salsburg dominating inequality for $\xi_\Lambda(\delta_x \mid B)$. -/
theorem absCorrSeries_diracConfig_le_tsum_ksKernel {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) (Λ : Set X) (x : X) (B : Finset X) :
    absCorrSeries V z Λ (diracConfig x) (finsetConfig B) ≤
      ‖z x‖ₑ * ∑' Y : {Y : Finset X // (Y : Set X) ⊆ Λ \ (B : Set X)},
        ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig B)‖ₑ *
          absCorrSeries V z Λ (finsetConfig Y.1) (finsetConfig B) := by
  let w := restrictActivity Λ fun y ↦ ‖z y‖ₑ
  have h1 : poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V (diracConfig x) l (finsetConfig B)‖ₑ) ≤
      ∑' k : X →₀ ℕ, configPow w k / (configFactorial k : ℝ≥0∞) *
        ‖ksKernel V (diracConfig x) k (finsetConfig B)‖ₑ *
        poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V k l (finsetConfig B)‖ₑ) := by
    refine (poissonEvalENNReal_mono'
      (g₂ := fun l ↦ genPoissonConv (fun ks : Fin 2 → (X →₀ ℕ) ↦
        ‖ksKernel V (diracConfig x) (ks 0) (finsetConfig B)‖ₑ *
          ‖convBoltzmann V (ks 0) (ks 1) (finsetConfig B)‖ₑ) l)
      fun l ↦ ?_).trans (le_of_eq ?_)
    · have hks := convBoltzmann_eq_genPoissonConv_ksKernel V (diracConfig x) 0 l (finsetConfig B)
      rw [add_zero, zero_add] at hks
      rw [hks, genPoissonConv_apply, genPoissonConv_apply]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun ks _ ↦ ?_)
      rw [eNorm_mul, eNorm_mul, zero_add,
        show ‖(multiMultinomial l ks : ℂ)‖ₑ = (multiMultinomial l ks : ℝ≥0∞) by
          simp [eNorm_eq_nnNorm]]
    · rw [poissonEvalENNReal_genPoissonConv, ← (fin2PairEquiv (X →₀ ℕ)).tsum_eq, tsum_prod']
      refine tsum_congr fun k ↦ ?_
      simp only [fin2PairEquiv, Equiv.coe_fn_mk, Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, poissonEvalENNReal_def, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
  rw [absCorrSeries_def, configPow_diracConfig]
  refine mul_le_mul_right (h1.trans (le_of_eq ?_)) _
  refine tsum_eq_tsum_of_ne_zero_bij (fun Y ↦ finsetConfig Y.1.1)
    (fun Y₁ Y₂ heq ↦ Subtype.ext <| Subtype.ext <| Finset.ext fun y ↦ by
      have hy := congrArg (fun f : X →₀ ℕ ↦ f y) heq
      rw [finsetConfig_apply, finsetConfig_apply] at hy
      by_cases h1 : y ∈ Y₁.1.1 <;> by_cases h2 : y ∈ Y₂.1.1 <;> simp_all) ?_ fun Y ↦ by
    have hsup : IsSupportedOn (finsetConfig Y.1.1) Λ := isSupportedOn_iff.mpr fun y hy ↦ by
      rw [finsetConfig_apply] at hy
      split_ifs at hy with hyY
      · exact (Y.1.2 hyY).1
      · exact absurd rfl hy
    rw [configPow_restrictActivity_eq_of_isSupportedOn hsup,
      configFactorial_eq_one_of_isSimpleConfig (isSimpleConfig_finsetConfig Y.1.1), Nat.cast_one,
      div_one, absCorrSeries_def]; ring
  intro k hk; simp only [Function.mem_support] at hk
  have hcs : IsCondSimpleConfig k (finsetConfig B) := by
    by_contra hnc; apply hk
    rw [show poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V k l (finsetConfig B)‖ₑ) = 0 by
      rw [poissonEvalENNReal_def]; simp [hV.convBoltzmann_eq_zero_of_not_isCondSimpleConfig hnc],
      mul_zero]
  have hsup : IsSupportedOn k Λ := by
    by_contra hns; apply hk
    rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hns, ENNReal.zero_div, zero_mul,
      zero_mul]
  have hsub : (k.support : Set X) ⊆ Λ \ (B : Set X) := fun y hy ↦ by
    have hky : k y ≠ 0 := Finsupp.mem_support_iff.mp hy
    refine ⟨isSupportedOn_iff.mp hsup y hky, fun hyB ↦ ?_⟩
    have hB0 := (isCondSimpleConfig_iff.mp hcs).2 y hky
    rw [finsetConfig_apply] at hB0; simp [Finset.mem_coe.mp hyB] at hB0
  have hkeq : finsetConfig k.support = k := by
    ext y; rw [finsetConfig_apply]
    have hle := isSimpleConfig_iff.mp (isCondSimpleConfig_iff.mp hcs).1 y
    by_cases hy : y ∈ k.support
    · have hky : k y ≠ 0 := Finsupp.mem_support_iff.mp hy; simp [hy]; lia
    · simp [hy, Finsupp.notMem_support_iff.mp hy]
  refine ⟨⟨⟨k.support, hsub⟩, ?_⟩, hkeq⟩
  simp only [Function.mem_support, absCorrSeries_def]; rw [hkeq]
  rw [configPow_restrictActivity_eq_of_isSupportedOn hsup,
    configFactorial_eq_one_of_isSimpleConfig (isCondSimpleConfig_iff.mp hcs).1, Nat.cast_one,
    div_one] at hk
  simpa [mul_left_comm, mul_assoc] using hk

private lemma boltzmannFactor_nsmul_diracConfig_add_eq_zero {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) {m : ℕ} (hm : 2 ≤ m) (x : X) (k : X →₀ ℕ) :
    boltzmannFactor V (m • diracConfig x + k) = 0 :=
  hV.boltzmannFactor_eq_zero_of_not_isSimpleConfig fun hs ↦ by
    have hx := isSimpleConfig_iff.mp hs x
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, diracConfig_apply_self,
      mul_one] at hx; lia

/-- Single-site insertion dominating bound for
$\pi^{|z| \mathbf 1_{\Lambda \cup \{x\}}}[|\kappa|]$. -/
theorem poissonEvalENNReal_boltzmannFactor_insert_le {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {Λ : Set X} {x : X} (hx : x ∉ Λ) :
    poissonEvalENNReal (restrictActivity (insert x Λ) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ ‖boltzmannFactor V n‖ₑ) ≤
      poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ) (fun n ↦ ‖boltzmannFactor V n‖ₑ) *
        (1 + absCorrSeries V z Λ (diracConfig x) 0) := by
  rw [restrictActivity_insert_eq_add hx, poissonEvalENNReal_add,
    poissonEvalENNReal_restrictActivity_singleton, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide), pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, div_one, one_mul, zero_smul, one_smul, poissonShiftENNReal_apply,
      shiftDeriv_zero, poissonShiftENNReal_apply, mul_add, mul_one]
    refine add_le_add_right ?_ _
    rw [show shiftDeriv (diracConfig x) (fun n ↦ ‖boltzmannFactor V n‖ₑ) =
        fun n ↦ ‖poissonConv (boltzmannFactor V) (fun k ↦ convBoltzmann V (diracConfig x) k 0) n‖ₑ
        from funext fun n ↦ by
          rw [shiftDeriv_apply, ← shiftDeriv_apply (diracConfig x) (boltzmannFactor V) n,
            shiftDeriv_diracConfig_boltzmannFactor],
      absCorrSeries_def, configPow_diracConfig]
    exact (mul_le_mul_right (poissonEvalENNReal_enorm_poissonConv_le _ _ _) _).trans
      (le_of_eq (by ring))
  · intro m hm
    have h2 : 2 ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; lia
    rw [poissonShiftENNReal_apply, poissonEvalENNReal_def]
    simp [shiftDeriv_apply, boltzmannFactor_nsmul_diracConfig_add_eq_zero hV h2]

/-- Single-site partition function insertion identity
$Z_{\Lambda \cup \{x\}}(z) = Z_\Lambda(z) (1 + \widehat z_\Lambda(x, z))$. -/
theorem volPartitionFun_insert {X : Type*} {V : Potential X} (hV : IsSimplePotential V) {z : X → ℂ}
    {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (hZ : poissonEvalENNReal (restrictActivity Λ fun y ↦ ‖z y‖ₑ)
      (fun n ↦ ‖boltzmannFactor V n‖ₑ) < ⊤)
    (hξ : absCorrSeries V z Λ (diracConfig x) 0 < ⊤) :
    volPartitionFun V z (insert x Λ) = volPartitionFun V z Λ * (1 + effectiveActivity V z Λ x) := by
  have hadd_lt : poissonEvalENNReal
      (fun y ↦ ‖restrictActivity {x} z y‖ₑ + ‖restrictActivity Λ z y‖ₑ)
      (fun n ↦ ‖boltzmannFactor V n‖ₑ) < ⊤ := by
    rw [enorm_restrictActivity_insert_add hx]
    exact lt_of_le_of_lt (poissonEvalENNReal_boltzmannFactor_insert_le hV z hx)
      (ENNReal.mul_lt_top hZ (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hξ⟩))
  rw [volPartitionFun_def, partitionFun_def, restrictActivity_insert_eq_add hx,
    poissonEval_add hadd_lt, poissonEval_restrictActivity_singleton,
    tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide), pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, div_one, one_mul, zero_smul, one_smul, poissonShift_apply,
      shiftDeriv_zero, ← partitionFun_def, ← volPartitionFun_def, poissonShift_apply]
    by_cases hzx : z x = 0
    · simp [effectiveActivity_def, hzx]
    rw [shiftDeriv_diracConfig_boltzmannFactor,
      poissonEval_poissonConv (by rwa [enorm_restrictActivity])
        (by rw [enorm_restrictActivity]; exact poissonEvalENNReal_convBoltzmann_lt_top hzx hξ),
      ← partitionFun_def, ← volPartitionFun_def, poissonEval_convBoltzmann_diracConfig_zero,
      effectiveActivity_def]; ring
  · intro m hm
    have h2 : 2 ≤ m := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; lia
    rw [poissonShift_apply, poissonEval_def]
    simp [shiftDeriv_apply, boltzmannFactor_nsmul_diracConfig_add_eq_zero hV h2]

private lemma isSupportedOn_insert_not_iff {X : Type*} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    {n : X →₀ ℕ} (hsup : IsSupportedOn n (insert x Λ)) :
    ¬ IsSupportedOn n Λ ↔ n x ≠ 0 := by
  rw [isSupportedOn_iff]; push Not
  refine ⟨fun ⟨y, hny, hyΛ⟩ ↦ ?_, fun hnx ↦ ⟨x, hnx, hx⟩⟩
  rcases Set.mem_insert_iff.mp (isSupportedOn_iff.mp hsup y hny) with rfl | hy'
  · exact hny
  · exact (hyΛ hy').elim

private lemma shiftDeriv_nsmul_ite_ursellFun {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) {m : ℕ} (hm : m ≠ 0) (x : X) :
    shiftDeriv (m • diracConfig x) (fun n ↦ if n x = 0 then 0 else ursellFun V n) =
      fun k ↦ (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ) *
        poissonConvPow (fun l ↦ convBoltzmann V (diracConfig x) l 0) m k := by
  ext k
  have hne : (m • diracConfig x + k) x ≠ 0 := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, diracConfig_apply_self,
      mul_one]; lia
  have hcl := congrFun
    (hV.shiftDeriv_nsmul_diracConfig_condUrsell (Nat.pos_of_ne_zero hm) x 0) k
  rw [shiftDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ursellFun_def]
  rwa [shiftDeriv_apply] at hcl

private lemma poissonEvalENNReal_ursellFun_insert_diff_eq {X : Type*} (V : Potential X) (z : X → ℂ)
    {Λ : Set X} {x : X} (hx : x ∉ Λ) :
    poissonEvalENNReal (fun y ↦ ‖z y‖ₑ)
        (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
          (Classical.propDecidable _) ‖ursellFun V n‖ₑ 0) =
      poissonEvalENNReal (restrictActivity (insert x Λ) fun y ↦ ‖z y‖ₑ)
        (fun n ↦ if n x = 0 then 0 else ‖ursellFun V n‖ₑ) := by
  rw [poissonEvalENNReal_def, poissonEvalENNReal_def]; refine tsum_congr fun n ↦ ?_
  by_cases hsup : IsSupportedOn n (insert x Λ)
  · rw [configPow_restrictActivity_eq_of_isSupportedOn hsup]
    by_cases hnx : n x = 0
    · simp [hsup, hnx, mt (isSupportedOn_insert_not_iff hx hsup).mp (not_not.mpr hnx)]
    · simp [hsup, hnx, (isSupportedOn_insert_not_iff hx hsup).mpr hnx]
  · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hsup, ENNReal.zero_div, zero_mul]
    simp [hsup]

/-- Single-site Mayer series difference dominating bound. -/
theorem poissonEvalENNReal_ursellFun_insert_diff_le {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {Λ : Set X} {x : X} (hx : x ∉ Λ) :
    poissonEvalENNReal (fun y ↦ ‖z y‖ₑ)
        (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
          (Classical.propDecidable _) ‖ursellFun V n‖ₑ 0) ≤
      ∑' m : ℕ, if m = 0 then 0 else (absCorrSeries V z Λ (diracConfig x) 0) ^ m / (m : ℝ≥0∞) := by
  rw [poissonEvalENNReal_ursellFun_insert_diff_eq V z hx, restrictActivity_insert_eq_add hx,
    poissonEvalENNReal_add, poissonEvalENNReal_restrictActivity_singleton]
  refine tsum_le_tsum fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, zero_smul, poissonShiftENNReal_apply, shiftDeriv_zero,
      poissonEvalENNReal_def]
    rw [tsum_congr (g := fun _ ↦ (0 : ℝ≥0∞)) (fun k ↦ by
      by_cases hsup : IsSupportedOn k Λ
      · simp [show k x = 0 by by_contra h; exact hx (isSupportedOn_iff.mp hsup x h)]
      · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hsup, ENNReal.zero_div,
          zero_mul]), tsum_zero, mul_zero]
  · simp only [hm, ↓reduceIte]
    let w := restrictActivity Λ fun y ↦ ‖z y‖ₑ
    have hfun : shiftDeriv (m • diracConfig x) (fun n ↦ if n x = 0 then 0 else ‖ursellFun V n‖ₑ) =
        fun k ↦ ((m - 1).factorial : ℝ≥0∞) *
          ‖poissonConvPow (fun l ↦ convBoltzmann V (diracConfig x) l 0) m k‖ₑ := by
      ext k
      have hsh := congrArg (fun z : ℂ ↦ ‖z‖ₑ) (congrFun (shiftDeriv_nsmul_ite_ursellFun hV hm x) k)
      rw [shiftDeriv_apply] at hsh ⊢
      rw [show (if (m • diracConfig x + k) x = 0 then (0 : ℝ≥0∞) else
          ‖ursellFun V (m • diracConfig x + k)‖ₑ) =
          ‖if (m • diracConfig x + k) x = 0 then 0 else ursellFun V (m • diracConfig x + k)‖ₑ by
        split_ifs <;> simp, hsh, eNorm_mul, eNorm_mul, eNorm_pow, eNorm_neg, eNorm_one, one_pow,
        one_mul, show ‖((m - 1).factorial : ℂ)‖ₑ = ((m - 1).factorial : ℝ≥0∞) by
          simp [eNorm_eq_nnNorm]]
    rw [poissonShiftENNReal_apply, hfun, poissonEvalENNReal_const_mul]
    refine (mul_le_mul_right (mul_le_mul_right
      (poissonEvalENNReal_enorm_poissonConvPow_le w _ m) _) _).trans (le_of_eq ?_)
    have hfac_eq : (m.factorial : ℝ≥0∞) = (m : ℝ≥0∞) * ((m - 1).factorial : ℝ≥0∞) := by
      exact_mod_cast (Nat.mul_factorial_pred hm).symm
    rw [div_eq_mul_inv, hfac_eq, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm))
        (Or.inl (ENNReal.natCast_ne_top _)),
      show ‖z x‖ₑ ^ m * ((m : ℝ≥0∞)⁻¹ * ((m - 1).factorial : ℝ≥0∞)⁻¹) *
          (((m - 1).factorial : ℝ≥0∞) *
            poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V (diracConfig x) l 0‖ₑ) ^ m) =
        ‖z x‖ₑ ^ m * poissonEvalENNReal w (fun l ↦ ‖convBoltzmann V (diracConfig x) l 0‖ₑ) ^ m *
          (m : ℝ≥0∞)⁻¹ * (((m - 1).factorial : ℝ≥0∞)⁻¹ * ((m - 1).factorial : ℝ≥0∞)) by ring,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (ENNReal.natCast_ne_top _), mul_one, ← mul_pow, ← div_eq_mul_inv,
      absCorrSeries_def, configPow_diracConfig]

/-- Single-site Mayer series difference expansion. -/
theorem poissonEval_ursellFun_insert_diff_eq_tsum {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) {z : X → ℂ} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (hlt : absCorrSeries V z Λ (diracConfig x) 0 < 1) :
    poissonEval z (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
        (Classical.propDecidable _) (ursellFun V n) 0) =
      ∑' m : ℕ, if m = 0 then 0 else
        (-1 : ℂ) ^ (m - 1) * (effectiveActivity V z Λ x) ^ m / (m : ℂ) := by
  have heq_eval : poissonEval z (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
        (Classical.propDecidable _) (ursellFun V n) 0) =
      poissonEval (restrictActivity (insert x Λ) z)
        (fun n ↦ if n x = 0 then 0 else ursellFun V n) := by
    rw [poissonEval_def, poissonEval_def]; refine tsum_congr fun n ↦ ?_
    by_cases hsup : IsSupportedOn n (insert x Λ)
    · rw [configPow_restrictActivity_eq_of_isSupportedOn hsup]
      by_cases hnx : n x = 0
      · simp [hsup, hnx, mt (isSupportedOn_insert_not_iff hx hsup).mp (not_not.mpr hnx)]
      · simp [hsup, hnx, (isSupportedOn_insert_not_iff hx hsup).mpr hnx]
    · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hsup, zero_div, zero_mul]
      simp [hsup]
  have hadd_lt : poissonEvalENNReal
      (fun y ↦ ‖restrictActivity {x} z y‖ₑ + ‖restrictActivity Λ z y‖ₑ)
      (fun n ↦ ‖if n x = 0 then 0 else ursellFun V n‖ₑ) < ⊤ := by
    rw [enorm_restrictActivity_insert_add hx,
      show (fun n ↦ ‖if n x = 0 then 0 else ursellFun V n‖ₑ) =
        fun n ↦ if n x = 0 then 0 else ‖ursellFun V n‖ₑ from funext fun n ↦ by split_ifs <;> simp,
      ← poissonEvalENNReal_ursellFun_insert_diff_eq V z hx]
    refine (poissonEvalENNReal_ursellFun_insert_diff_le hV z hx).trans_lt <|
      (tsum_le_tsum fun m ↦ ?_).trans_lt (by
        rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt))
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have h1m : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast Nat.pos_of_ne_zero hm
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1m)
  rw [heq_eval, restrictActivity_insert_eq_add hx, poissonEval_add hadd_lt,
    poissonEval_restrictActivity_singleton]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, zero_smul, poissonShift_apply, shiftDeriv_zero, poissonEval_def]
    rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) (fun k ↦ by
      by_cases hsup : IsSupportedOn k Λ
      · simp [show k x = 0 by
          by_contra h; exact hx (isSupportedOn_iff.mp hsup x h)]
      · rw [configPow_restrictActivity_eq_zero_of_not_isSupportedOn hsup, zero_div, zero_mul]),
      tsum_zero, mul_zero]
  · simp only [hm, ↓reduceIte]
    by_cases hzx : z x = 0
    · simp [effectiveActivity_def, hzx, zero_pow hm]
    rw [poissonShift_apply, shiftDeriv_nsmul_ite_ursellFun hV hm x, poissonEval_const_mul,
      poissonEval_poissonConvPow (by
        rw [enorm_restrictActivity]
        exact poissonEvalENNReal_convBoltzmann_lt_top hzx (hlt.trans ENNReal.one_lt_top)) m,
      poissonEval_convBoltzmann_diracConfig_zero, effectiveActivity_def]
    have hfac_eq : (m.factorial : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred hm).symm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hfac0 : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac_eq, mul_pow]; field_simp [hm0, hfac0]

/-- Logarithmic single-site Mayer series difference identity
$\pi^z[\varphi \mathbf 1_{\mathbf N(\Lambda \cup \{x\}) \setminus \mathbf N(\Lambda)}] =
\log(1 + \widehat z_\Lambda(x, z))$. -/
theorem poissonEval_ursellFun_insert_diff {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    {z : X → ℂ} {Λ : Set X} {x : X} (hx : x ∉ Λ)
    (hlt : absCorrSeries V z Λ (diracConfig x) 0 < 1) :
    poissonEval z (fun n ↦ @ite _ (IsSupportedOn n (insert x Λ) ∧ ¬ IsSupportedOn n Λ)
        (Classical.propDecidable _) (ursellFun V n) 0) =
      Complex.log (1 + effectiveActivity V z Λ x) := by
  rw [poissonEval_ursellFun_insert_diff_eq_tsum hV hx hlt,
    ← (Complex.hasSum_taylorSeries_log (norm_effectiveActivity_lt_one hlt)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]; rw [show m + 1 = (m - 1) + 2 by lia, pow_add]; norm_num

end Papers.arxiv_2606_29404
