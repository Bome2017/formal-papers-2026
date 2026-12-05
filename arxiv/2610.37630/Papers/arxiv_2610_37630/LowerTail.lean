module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.ClusterExpansion
public import PaperLib.Analysis.BooleanFunction.BooleanReverseHypercontractivity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Tail Bound for the Normalized Partition Function via Reverse Hypercontractivity

Formalization under standard Lean axioms of Section 5.2 of Qiang Wu,
*"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`):

- **Product and Boolean reverse hypercontractivity**: Mossel–Oleszkiewicz–Sen product reverse
  hypercontractive inequality (`mos_product_reverse_hypercontractivity`), hypercube noise kernel
  representation and Walsh monomial eigenfunction identity $\mathsf N_\vartheta w_B =
  \vartheta^{|B|} w_B$ (`noiseOp_eq_cubeExpect_prod`, `noiseOp_sign_monomial`), and negative-moment
  reverse hypercontractivity on the sign hypercube (`hypercube_reverse_hypercontractivity`).
- **Bounded-coupling event and disorder union bound**: definition of $\mathcal B_N$
  (`boundedCouplingEvent`), equivalence with the order-grouped intersection
  (`boundedCouplingEvent_eq_iInter`), uniform coupling and edge-weight bounds $|x_e| \le \beta_0 c$
  and $|\omega_e| \le \theta / 2$ on $\mathcal B_N$
  (`abs_scaledCoupling_le_of_mem_boundedCouplingEvent`,
  `abs_edgeWeight_le_of_mem_boundedCouplingEvent`), and union bound $\mathbb P(\mathcal B_N^c) \le
  \tau_N$ (`prob_compl_boundedCouplingEvent_le`).
- **Sign-magnitude randomization, inflated sign function, and lower-tail bound**: joint product-law
  invariance under sign flips (`IsIIDDisorder.map_eq_pi`, `IsIIDDisorder.signMul`,
  `integral_disorder_eq_integral_cubeExpect_signAbs`), inflated sign function $f(\epsilon)$
  (`inflatedSignFn`) with cluster expansion, strict positivity on $\mathcal B_N$, unit mean, noise
  identity $(\mathsf N_\theta f)(\epsilon) = \widehat Z_N(\epsilon \odot |J|)$, conditional second
  moment (`cubeExpect_inflatedSignFn_sq`), truncated negative-moment estimate
  $\mathbb E[\widehat Z_N^{-s} \mathbf 1_{\mathcal B_N}] \le C_+$
  (`integral_indicator_normPartitionFn_neg_rpow_le`), and lower-tail probability bound
  $\mathbb P(\widehat Z_N < z) \le C_+ z^s + \tau_N$ (`prob_normPartitionFn_lt_le`, plus the
  concrete Gaussian Sherrington–Kirkpatrick specialization
  `prob_normPartitionFn_lt_le_sk_gaussian`).

## Main declarations

- `Papers.arxiv_2610_37630.mos_product_reverse_hypercontractivity`,
  `Papers.arxiv_2610_37630.noiseOp_eq_cubeExpect_prod`,
  `Papers.arxiv_2610_37630.noiseOp_sign_monomial`,
  `Papers.arxiv_2610_37630.hypercube_reverse_hypercontractivity`.
- `Papers.arxiv_2610_37630.boundedCouplingEvent`,
  `Papers.arxiv_2610_37630.boundedCouplingEvent_eq_iInter`,
  `Papers.arxiv_2610_37630.abs_scaledCoupling_le_of_mem_boundedCouplingEvent`,
  `Papers.arxiv_2610_37630.abs_edgeWeight_le_of_mem_boundedCouplingEvent`,
  `Papers.arxiv_2610_37630.prob_compl_boundedCouplingEvent_le`.
- `Papers.arxiv_2610_37630.inflatedSignFn`,
  `Papers.arxiv_2610_37630.inflatedSignFn_eq_sum_walshChar`,
  `Papers.arxiv_2610_37630.inflatedSignFn_eq_sum_cluster`,
  `Papers.arxiv_2610_37630.inflatedSignFn_pos_of_mem_boundedCouplingEvent`,
  `Papers.arxiv_2610_37630.cubeExpect_inflatedSignFn`,
  `Papers.arxiv_2610_37630.noiseOp_inflatedSignFn`,
  `Papers.arxiv_2610_37630.cubeExpect_inflatedSignFn_sq`,
  `Papers.arxiv_2610_37630.cubeExpect_normPartitionFn_signAbs_neg_rpow_le`,
  `Papers.arxiv_2610_37630.integral_cubeExpect_inflatedSignFn_sq_eq`,
  `Papers.arxiv_2610_37630.integral_disorder_eq_integral_cubeExpect_signAbs`,
  `Papers.arxiv_2610_37630.integral_indicator_normPartitionFn_neg_rpow_le`,
  `Papers.arxiv_2610_37630.prob_normPartitionFn_lt_le`,
  `Papers.arxiv_2610_37630.prob_normPartitionFn_lt_le_sk_gaussian`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 5.2
  (`\label{subsec:lower-tail}`, L1459–1624):
  - Lemma 5.3 (`\label{lem:MOS}`, L1492–1500): `mos_product_reverse_hypercontractivity`.
  - Sign-cube noise operator and monomial eigenfunctions (L1505–1530):
    `noiseOp_eq_cubeExpect_prod`, `prodMarkovOp_log_inv_eq_noiseOp`, `avg_one_add_sign_mul`,
    `noiseOp_sign_monomial`.
  - Lemma 5.4 (`\label{lem:reverse-hypercontractivity}`, `\eqref{eq:reverse-hypercontractivity}`,
    L1536–1560): `hypercube_reverse_hypercontractivity`,
    `cubeExpect_noiseOp_tempRatio_neg_lowerTailExp_le`.
  - Bounded-coupling event and union bound (`\eqref{eq:bounded-coupling-event}`, L1566–1572):
    `boundedCouplingEvent`, `boundedCouplingEvent_eq_iInter`,
    `abs_scaledCoupling_le_of_mem_boundedCouplingEvent`,
    `abs_edgeWeight_le_of_mem_boundedCouplingEvent`, `prob_compl_boundedCouplingEvent_le`.
  - Proposition 5.5 (`\label{prop:lower-tail}`, `\eqref{eq:lower-tail}`,
    `\eqref{eq:inflated-sign-function}`, `\eqref{eq:conditional-second-moment}`, L1573–1623):
    `IsIIDDisorder.map_eq_pi`, `IsIIDDisorder.signMul`,
    `integral_disorder_eq_integral_cubeExpect_signAbs`, `inflatedSignFn`,
    `inflatedSignFn_eq_sum_walshChar`, `inflatedSignFn_eq_sum_cluster`,
    `inflatedSignFn_pos_of_mem_boundedCouplingEvent`, `cubeExpect_inflatedSignFn`,
    `noiseOp_inflatedSignFn`, `cubeExpect_inflatedSignFn_sq`,
    `cubeExpect_normPartitionFn_signAbs_neg_rpow_le`, `integral_cubeExpect_inflatedSignFn_sq_eq`,
    `integral_indicator_normPartitionFn_neg_rpow_le`, `prob_normPartitionFn_lt_le`,
    `prob_normPartitionFn_lt_le_sk_gaussian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_sq
  abs_boolSign)
open scoped BigOperators BooleanFunction

/-! ### Reverse Hypercontractivity and Sign-Cube Noise Operator -/

section ReverseHypercontractivity

private lemma sum_boolCube_congr_inst {ι : Type*} {i1 i2 : Fintype (ι → Bool)}
    (g : (ι → Bool) → ℝ) :
    (@Finset.sum (ι → Bool) ℝ _ (@Finset.univ _ i1) g) =
      (@Finset.sum (ι → Bool) ℝ _ (@Finset.univ _ i2) g) := by
  congr 1; ext x; simp

/-- Reverse hypercontractive inequality on a finite product probability space: for every strictly
positive function $f > 0$, exponents $q < p < 1$, and time $t \ge \log\frac{1 - q}{1 - p}$, the
product Markov semigroup satisfies $\|T_t f\|_q \ge \|f\|_p$. -/
theorem mos_product_reverse_hypercontractivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    {q p t : ℝ} (hqp : q < p) (hp1 : p < 1)
    (ht : Real.log ((1 - q) / (1 - p)) ≤ t)
    {f : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) :
    prodMarkovPowerNorm μ p f ≤ prodMarkovPowerNorm μ q (prodMarkovOp μ t f) :=
  BooleanFunction.mos_reverse_hypercontractivity hμ hμ_sum hqp.le hp1 ht hf

/-- Representation of the Boolean noise operator $\mathsf N_\vartheta$ on $\{-1, 1\}^\iota$ as
uniform expectation against the product kernel $\prod_{i \in \iota} (1 + \vartheta \epsilon_i
\eta_i)$. -/
theorem noiseOp_eq_cubeExpect_prod {ι : Type*} [Fintype ι] (θ : ℝ)
    (f : (ι → Bool) → ℝ) (ε : ι → Bool) :
    noiseOp θ f ε =
      cubeExpect (fun η ↦ f η * ∏ i : ι, (1 + θ * boolSign (ε i) * boolSign (η i))) := by
  rw [noiseOp_eq_sum_noiseKernel, cubeExpect_def]
  have hterm : ∀ η : ι → Bool, noiseKernel θ ε η * f η =
      (f η * ∏ i : ι, (1 + θ * boolSign (ε i) * boolSign (η i))) /
        (2 : ℝ) ^ Fintype.card ι := by
    intro η
    rw [noiseKernel_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  simp_rw [hterm, ← Finset.sum_div]

/-- Identification of the Boolean noise operator $\mathsf N_\vartheta$ with the uniform two-point
product Markov semigroup $T_{\log(1 / \vartheta)}$ for $\vartheta > 0$. -/
theorem prodMarkovOp_log_inv_eq_noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ℝ} (hθ : 0 < θ) (f : (ι → Bool) → ℝ) (ε : ι → Bool) :
    prodMarkovOp (fun (_ : ι) (_ : Bool) ↦ (1 / 2 : ℝ)) (Real.log (1 / θ)) f ε =
      noiseOp θ f ε :=
  BooleanFunction.prodMarkovOp_bool_eq_noiseOp hθ f ε

/-- Single-coordinate uniform sign averages $\frac{1}{2}\sum_{\eta_i = \pm 1}(1 + \vartheta
\epsilon_i \eta_i) = 1$ and $\frac{1}{2}\sum_{\eta_i = \pm 1} \eta_i (1 + \vartheta \epsilon_i
\eta_i) = \vartheta \epsilon_i$. -/
theorem avg_one_add_sign_mul (θ : ℝ) (b : Bool) :
    ((1 / 2 : ℝ) * ∑ η : Bool, (1 + θ * boolSign b * boolSign η)) = 1 ∧
      ((1 / 2 : ℝ) * ∑ η : Bool, boolSign η * (1 + θ * boolSign b * boolSign η)) =
        θ * boolSign b := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases b <;> simp only [boolSign_false, boolSign_true] <;> constructor <;> ring

/-- Action of the Boolean noise operator on Walsh sign monomials $w_B(\epsilon) =
\prod_{i \in B} \epsilon_i$: $(\mathsf N_\vartheta w_B)(\epsilon) = \vartheta^{|B|} w_B(\epsilon)$.
-/
theorem noiseOp_sign_monomial {ι : Type*} [Fintype ι] (θ : ℝ) (B : Finset ι)
    (ε : ι → Bool) :
    noiseOp θ (walshChar B) ε = θ ^ B.card * walshChar B ε :=
  congrFun (BooleanFunction.noiseOp_walshChar θ B) ε

/-- Negative-moment reverse hypercontractivity on the sign hypercube: for $0 < \vartheta < 1$,
$s = \vartheta^{-1/2} - 1$, and every strictly positive $f : (\iota \to \mathrm{Bool}) \to
(0, \infty)$ with $\mathbb E[f] = 1$, $\mathbb E[(\mathsf N_\vartheta f)^{-s}] \le \mathbb E[f^2]$.
-/
theorem hypercube_reverse_hypercontractivity {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ ε, 0 < f ε) (hf_mean : cubeExpect f = 1) :
    cubeExpect (fun ε ↦ (noiseOp θ f ε) ^ (-(θ ^ (-(1 / 2 : ℝ)) - 1))) ≤
      cubeExpect (fun ε ↦ f ε ^ 2) :=
  BooleanFunction.reverse_hypercontractivity_noiseOp hθ0 hθ1 hf hf_mean

/-- Specialization of negative-moment reverse hypercontractivity on the interaction sign cube
`Interaction M N → Bool` at correlation $\theta = \beta_0 / \beta_+$ and exponent
$s = \theta^{-1/2} - 1$. -/
lemma cubeExpect_noiseOp_tempRatio_neg_lowerTailExp_le (M : MixedSpinOrders) (N : ℕ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    {f : (Interaction M N → Bool) → ℝ} (hf : ∀ ε, 0 < f ε) (hf_mean : cubeExpect f = 1) :
    cubeExpect (fun ε ↦ (noiseOp (tempRatio M β₀) f ε) ^ (-lowerTailExp M β₀)) ≤
      cubeExpect (fun ε ↦ f ε ^ 2) := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  rw [lowerTailExp_def]
  exact hypercube_reverse_hypercontractivity hθ0 hθ1 hf hf_mean

end ReverseHypercontractivity

/-! ### Bounded-Coupling Event $\mathcal B_N$ and Disorder Union Bound -/

section BoundedCouplingEvent

/-- Bounded-coupling event $\mathcal B_N$ on which every interaction $e \in \mathcal E_N$ satisfies
$|a_{|e|} J_e| \le c N^{(|e| - 1) / 2}$. -/
def boundedCouplingEvent (M : MixedSpinOrders) (N : ℕ) (c : ℝ) :
    Set (Interaction M N → ℝ) :=
  { J | ∀ e : Interaction M N,
    |M.coeff e.1.card * J e| ≤ c * (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2) }

lemma boundedCouplingEvent_def (M : MixedSpinOrders) (N : ℕ) (c : ℝ) :
    boundedCouplingEvent M N c =
      { J | ∀ e : Interaction M N,
        |M.coeff e.1.card * J e| ≤ c * (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2) } := by
  unfold boundedCouplingEvent; rfl

@[simp]
lemma mem_boundedCouplingEvent_iff (M : MixedSpinOrders) (N : ℕ) (c : ℝ)
    (J : Interaction M N → ℝ) :
    J ∈ boundedCouplingEvent M N c ↔
      ∀ e : Interaction M N,
        |M.coeff e.1.card * J e| ≤ c * (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2) := by
  unfold boundedCouplingEvent; rfl

/-- Decomposition of `boundedCouplingEvent` as the intersection over interaction orders
$p \in \mathcal P$ and order-$p$ hyperedges $e \in \mathcal E_{N, p}$. -/
theorem boundedCouplingEvent_eq_iInter (M : MixedSpinOrders) (N : ℕ) (c : ℝ) :
    boundedCouplingEvent M N c =
      ⋂ p ∈ M.orders,
        { J | ∀ e ∈ interactionsOfOrder M N p,
          |M.coeff p * J e| ≤ c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) } := by
  ext J
  simp only [mem_boundedCouplingEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    mem_interactionsOfOrder_iff]
  refine ⟨fun h p _ e he ↦ he ▸ h e, fun h e ↦ h e.1.card e.2 e rfl⟩

/-- Measurability of `boundedCouplingEvent M N c` in the product Borel $\sigma$-algebra on
`Interaction M N → ℝ`. -/
lemma measurableSet_boundedCouplingEvent (M : MixedSpinOrders) (N : ℕ) (c : ℝ) :
    MeasurableSet (boundedCouplingEvent M N c) := by
  have heq : boundedCouplingEvent M N c =
      ⋂ e : Interaction M N,
        (fun J : Interaction M N → ℝ ↦ |M.coeff e.1.card * J e|) ⁻¹'
          Set.Iic (c * (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) := by
    ext J; simp [mem_boundedCouplingEvent_iff]
  rw [heq]
  refine MeasurableSet.iInter fun e ↦ ?_
  exact (continuous_abs.comp (continuous_const.mul (continuous_apply e))).measurable
    measurableSet_Iic

/-- Membership in `boundedCouplingEvent` depends only on the coordinatewise coupling magnitudes
$|J_e|$. -/
lemma mem_boundedCouplingEvent_congr_abs {M : MixedSpinOrders} {N : ℕ} {c : ℝ}
    {J₁ J₂ : Interaction M N → ℝ} (habs : ∀ e, |J₁ e| = |J₂ e|) :
    J₁ ∈ boundedCouplingEvent M N c ↔ J₂ ∈ boundedCouplingEvent M N c := by
  simp only [mem_boundedCouplingEvent_iff, abs_mul, habs]

/-- Invariance of `boundedCouplingEvent` under replacing couplings by signed magnitudes
$\epsilon_e |J_e|$. -/
lemma signAbs_mem_boundedCouplingEvent_iff (M : MixedSpinOrders) (N : ℕ) (c : ℝ)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) :
    (fun e ↦ boolSign (ε e) * |J e|) ∈ boundedCouplingEvent M N c ↔
      J ∈ boundedCouplingEvent M N c :=
  mem_boundedCouplingEvent_congr_abs fun e ↦ by rw [abs_mul, abs_boolSign, one_mul, abs_abs]

private lemma monotone_tanh_real : Monotone Real.tanh := by
  intro x y hxy
  have hrew : ∀ t : ℝ, Real.tanh t = 1 - 2 / (Real.exp (2 * t) + 1) := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]
    have hinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden1 : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by
      have := Real.exp_pos t; positivity
    have hden2 : Real.exp t * Real.exp t + 1 ≠ 0 := by
      have := Real.exp_pos t; positivity
    rw [hexp2, hinv]
    field_simp [hpos, hden1, hden2]
    ring
  rw [hrew x, hrew y]
  have hden_x : 0 < Real.exp (2 * x) + 1 := by positivity
  have hle : Real.exp (2 * x) + 1 ≤ Real.exp (2 * y) + 1 := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)]
  have hdiv : 2 / (Real.exp (2 * y) + 1) ≤ 2 / (Real.exp (2 * x) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) hden_x hle
  linarith

private lemma abs_tanh_le_tanh_of_abs_le {x a : ℝ} (hxa : |x| ≤ a) :
    |Real.tanh x| ≤ Real.tanh a := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hxa
  refine abs_le.mpr ⟨?_, monotone_tanh_real hhi⟩
  rw [← Real.tanh_neg]
  exact monotone_tanh_real hlo

private lemma interaction_pos_N {M : MixedSpinOrders} {N : ℕ} (e : Interaction M N) :
    0 < (N : ℝ) := by
  have hcard : 2 ≤ e.1.card := M.two_le_order e.1.card e.2
  have hle : e.1.card ≤ N := by simpa using e.1.card_le_univ
  exact_mod_cast (by omega : 0 < N)

/-- On `boundedCouplingEvent M N (lowerTailCutoff M β₀)`, every scaled coupling $x_e$ satisfies
$|x_e| \le \beta_0 c = \mathrm{arctanh}(\theta / 2)$ for $\beta \in [0, \beta_0]$. -/
theorem abs_scaledCoupling_le_of_mem_boundedCouplingEvent {M : MixedSpinOrders} {N : ℕ}
    {β₀ β : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀)) (e : Interaction M N) :
    |scaledCoupling M N β J e| ≤ β₀ * lowerTailCutoff M β₀ := by
  have hN_pos : 0 < (N : ℝ) := interaction_pos_N e
  set s : ℝ := (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
  have hc_pos : 0 < lowerTailCutoff M β₀ := lowerTailCutoff_pos hβ₀ hsq
  have hbound : |M.coeff e.1.card * J e| ≤ lowerTailCutoff M β₀ * s :=
    (mem_boundedCouplingEvent_iff M N (lowerTailCutoff M β₀) J).mp hJ e
  rw [scaledCoupling_apply, show β * M.coeff e.1.card * J e = β * (M.coeff e.1.card * J e) by ring,
    abs_div, abs_mul, abs_of_nonneg hβ0, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  calc β * |M.coeff e.1.card * J e|
      ≤ β * (lowerTailCutoff M β₀ * s) := mul_le_mul_of_nonneg_left hbound hβ0
    _ ≤ β₀ * (lowerTailCutoff M β₀ * s) := mul_le_mul_of_nonneg_right hβ (by positivity)
    _ = β₀ * lowerTailCutoff M β₀ * s := by ring

/-- On `boundedCouplingEvent M N (lowerTailCutoff M β₀)`, every hyperbolic-tangent edge weight
$\omega_e = \tanh x_e$ satisfies $|\omega_e| \le \theta / 2$. -/
theorem abs_edgeWeight_le_of_mem_boundedCouplingEvent {M : MixedSpinOrders} {N : ℕ}
    {β₀ β : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀)) (e : Interaction M N) :
    |edgeWeight M N β J e| ≤ tempRatio M β₀ / 2 := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  have hx := abs_scaledCoupling_le_of_mem_boundedCouplingEvent hβ₀ hsq hβ0 hβ hJ e
  have hprod : β₀ * lowerTailCutoff M β₀ = realArctanh (tempRatio M β₀ / 2) := by
    rw [lowerTailCutoff_def, mul_div_cancel₀ _ hβ₀.ne']
  rw [edgeWeight_apply]
  calc |Real.tanh (scaledCoupling M N β J e)|
      ≤ Real.tanh (β₀ * lowerTailCutoff M β₀) := abs_tanh_le_tanh_of_abs_le hx
    _ = Real.tanh (realArctanh (tempRatio M β₀ / 2)) := by rw [hprod]
    _ = tempRatio M β₀ / 2 := tanh_realArctanh (by linarith) (by linarith)

/-- Union bound $\mathbb P(\mathcal B_N^c) \le \tau_N$ on the complement of `boundedCouplingEvent`
under i.i.d. disorder with marginal $\mu$. -/
theorem prob_compl_boundedCouplingEvent_le (M : MixedSpinOrders) (N : ℕ) (c : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J) :
    (P { ω | J ω ∉ boundedCouplingEvent M N c }).toReal ≤ disorderTailProb M μ N c := by
  have _ := hJ.isProb
  have _ := hJ.law_symm_unit.isProb
  let S : ℕ → Set ℝ := fun p ↦ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }
  have hS_meas : ∀ p : ℕ, MeasurableSet (S p) := fun p ↦
    (continuous_abs.comp (continuous_const.mul continuous_id)).measurable measurableSet_Ioi
  have hcompl_eq : { ω | J ω ∉ boundedCouplingEvent M N c } =
      ⋃ p ∈ M.orders, ⋃ e ∈ interactionsOfOrder M N p, (fun ω ↦ J ω e) ⁻¹' S p := by
    ext ω
    simp only [mem_boundedCouplingEvent_iff, not_forall, not_le, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_preimage, mem_interactionsOfOrder_iff, S]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨e.1.card, e.2, e, rfl, he⟩, ?_⟩
    rintro ⟨p, _, e, rfl, he⟩
    exact ⟨e, he⟩
  have hmarg_prob : ∀ p : ℕ, ∀ e ∈ interactionsOfOrder M N p,
      P ((fun ω ↦ J ω e) ⁻¹' S p) = μ (S p) := by
    intro p e _
    rw [← Measure.map_apply (hJ.measurable_entry e) (hS_meas p), hJ.marginal e]
  have hle_ennreal : P { ω | J ω ∉ boundedCouplingEvent M N c } ≤
      ∑ p ∈ M.orders, (Nat.choose N p : ENNReal) * μ (S p) := by
    rw [hcompl_eq]
    refine (measure_biUnion_finset_le M.orders _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    refine (measure_biUnion_finset_le (interactionsOfOrder M N p) _).trans ?_
    rw [Finset.sum_congr rfl (hmarg_prob p), Finset.sum_const, card_interactionsOfOrder M N hp,
      nsmul_eq_mul]
  have hfin_rhs : (∑ p ∈ M.orders, (Nat.choose N p : ENNReal) * μ (S p)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ (S p))
  have htoReal := ENNReal.toReal_mono hfin_rhs hle_ennreal
  rw [ENNReal.toReal_sum fun p _ ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ (S p))] at htoReal
  refine htoReal.trans_eq ?_
  rw [disorderTailProb_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

end BoundedCouplingEvent

/-! ### Symmetry Randomization, Inflated Sign Function, and Lower Tail Bound -/

section LowerTailProof

/-- Under `IsIIDDisorder M N P μ J`, the joint distribution of $J$ on `Interaction M N → ℝ` equals
the product measure $\bigotimes_{e \in \mathcal E_N} \mu$. -/
theorem IsIIDDisorder.map_eq_pi {M : MixedSpinOrders} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) :
    P.map J = Measure.pi (fun _ : Interaction M N ↦ μ) := by
  have _ := hJ.isProb
  have hind := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (f := fun e ω ↦ J ω e) (fun e ↦ (hJ.measurable_entry e).aemeasurable)).mp hJ.indep
  simpa [hJ.marginal] using hind

/-- Multiplying each coordinate $J_e$ by a fixed sign $\epsilon_e \in \{-1, 1\}$ preserves
`IsIIDDisorder`. -/
theorem IsIIDDisorder.signMul {M : MixedSpinOrders} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (ε : Interaction M N → Bool) :
    IsIIDDisorder M N P μ (fun ω e ↦ boolSign (ε e) * J ω e) where
  isProb := hJ.isProb
  law_symm_unit := hJ.law_symm_unit
  measurable_entry := fun e ↦ measurable_const.mul (hJ.measurable_entry e)
  indep := hJ.indep.comp (fun e x ↦ boolSign (ε e) * x) fun _ ↦ measurable_const.mul measurable_id
  marginal := fun e ↦ by
    have hm : Measurable (fun x : ℝ ↦ boolSign (ε e) * x) := measurable_const.mul measurable_id
    rw [show (fun ω ↦ boolSign (ε e) * J ω e) =
        (fun x ↦ boolSign (ε e) * x) ∘ (fun ω ↦ J ω e) from rfl,
      ← Measure.map_map hm (hJ.measurable_entry e), hJ.marginal e]
    cases ε e
    · simp [boolSign_false]
    · rw [boolSign_true, show (fun x : ℝ ↦ -1 * x) = Neg.neg by ext x; ring]
      exact hJ.law_symm_unit.symm

private lemma boolSign_xor_decide_lt_zero_mul_abs (b : Bool) (x : ℝ) :
    boolSign (Bool.xor b (decide (x < 0))) * |x| = boolSign b * x := by
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx, boolSign_not]
  · simp [hx, abs_of_nonneg (not_lt.mp hx)]

private noncomputable def signAbsEquiv {M : MixedSpinOrders} {N : ℕ} (y : Interaction M N → ℝ) :
    (Interaction M N → Bool) ≃ (Interaction M N → Bool) where
  toFun ε e := Bool.xor (ε e) (decide (y e < 0))
  invFun ε e := Bool.xor (ε e) (decide (y e < 0))
  left_inv ε := by ext e; dsimp only; cases ε e <;> cases decide (y e < 0) <;> rfl
  right_inv ε := by ext e; dsimp only; cases ε e <;> cases decide (y e < 0) <;> rfl

/-- Deterministic sign-cube reindexing identity: for any $G : (\mathcal E_N \to \mathbb R) \to
\mathbb R$ and array $y$, uniform averaging over $\epsilon \odot y$ equals uniform averaging over
$\epsilon \odot |y|$. -/
lemma cubeExpect_signMul_eq_cubeExpect_signAbs {M : MixedSpinOrders} {N : ℕ}
    (G : (Interaction M N → ℝ) → ℝ) (y : Interaction M N → ℝ) :
    cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * y e)) =
      cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |y e|)) := by
  rw [← cubeExpect_comp_equiv (signAbsEquiv y) (fun ε ↦ G (fun e ↦ boolSign (ε e) * |y e|))]
  congr 1; ext ε; congr 1; ext e
  exact (boolSign_xor_decide_lt_zero_mul_abs (ε e) (y e)).symm

/-- Symmetry randomization identity for measurable integrable observables of symmetric i.i.d.
disorder: $\mathbb E[G(J)] = \mathbb E\bigl[\mathbb E_\epsilon[G(\epsilon \odot |J|)]\bigr]$. -/
theorem integral_disorder_eq_integral_cubeExpect_signAbs (M : MixedSpinOrders) (N : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {G : (Interaction M N → ℝ) → ℝ} (hG_meas : Measurable G)
    (hG_int : Integrable (fun ω ↦ G (J ω)) P) :
    ∫ ω, G (J ω) ∂P =
      ∫ ω, cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |J ω e|)) ∂P := by
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
  have hpi_int : Integrable G (Measure.pi (fun _ : Interaction M N ↦ μ)) := by
    rw [← hJ.map_eq_pi]
    exact (integrable_map_measure hG_meas.aestronglyMeasurable hJ_meas.aemeasurable).mpr hG_int
  have hε_eq : ∀ ε : Interaction M N → Bool,
      ∫ ω, G (fun e ↦ boolSign (ε e) * J ω e) ∂P = ∫ ω, G (J ω) ∂P := by
    intro ε
    have hJε_meas : Measurable (fun ω e ↦ boolSign (ε e) * J ω e) :=
      measurable_pi_iff.mpr fun e ↦ measurable_const.mul (hJ.measurable_entry e)
    rw [← integral_map hJε_meas.aemeasurable hG_meas.aestronglyMeasurable,
      (hJ.signMul ε).map_eq_pi, ← hJ.map_eq_pi,
      integral_map hJ_meas.aemeasurable hG_meas.aestronglyMeasurable]
  have hε_int : ∀ ε : Interaction M N → Bool,
      Integrable (fun ω ↦ G (fun e ↦ boolSign (ε e) * J ω e)) P := by
    intro ε
    have hJε_meas : Measurable (fun ω e ↦ boolSign (ε e) * J ω e) :=
      measurable_pi_iff.mpr fun e ↦ measurable_const.mul (hJ.measurable_entry e)
    refine (integrable_map_measure hG_meas.aestronglyMeasurable hJε_meas.aemeasurable).mp ?_
    rwa [(hJ.signMul ε).map_eq_pi]
  simp_rw [← cubeExpect_signMul_eq_cubeExpect_signAbs G]
  have hcube_rw : ∀ ω : Ω, cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * J ω e)) =
      ((2 : ℝ) ^ Fintype.card (Interaction M N))⁻¹ *
        ∑ ε : Interaction M N → Bool, G (fun e ↦ boolSign (ε e) * J ω e) := by
    intro ω
    rw [cubeExpect_def,
      sum_boolCube_congr_inst (i1 := BooleanFunction.instFintypeBoolCube) (i2 := Pi.instFintype),
      div_eq_inv_mul]
  simp_rw [hcube_rw]
  rw [integral_const_mul, integral_finsetSum _ fun ε _ ↦ hε_int ε,
    Finset.sum_congr rfl fun ε _ ↦ hε_eq ε, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Fintype.card_bool, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

/-- Inflated sign function on the coupling-sign hypercube `Interaction M N → Bool`:
$$f(\epsilon) = \mathbb E_h \prod_{e \in \mathcal E_N}
  \left(1 + \frac{|\omega_e|}{\theta} \epsilon_e \sigma_e\right).$$ -/
noncomputable def inflatedSignFn (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) : ℝ :=
  tiltedSpinExpect N h (fun σ ↦ ∏ e : Interaction M N,
    (1 + (|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e) * walshChar e.1 σ))

lemma inflatedSignFn_def (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) :
    inflatedSignFn M N β₀ β h J ε =
      tiltedSpinExpect N h (fun σ ↦ ∏ e : Interaction M N,
        (1 + (|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e) *
          walshChar e.1 σ)) := by
  unfold inflatedSignFn; rfl

/-- Walsh–Fourier and cluster expansion of `inflatedSignFn`:
$$f(\epsilon) = \sum_{\Gamma \subseteq \mathcal E_N} (\tanh h)^{|\partial \Gamma|}
  \left(\prod_{e \in \Gamma} \frac{|\omega_e|}{\theta}\right) w_\Gamma(\epsilon).$$ -/
theorem inflatedSignFn_eq_sum_walshChar (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) :
    inflatedSignFn M N β₀ β h J ε =
      ∑ Γ : Finset (Interaction M N),
        (Real.tanh h ^ (oddVertices Γ).card *
          ∏ e ∈ Γ, (|edgeWeight M N β J e| / tempRatio M β₀)) * walshChar Γ ε := by
  rw [inflatedSignFn_def]
  have hrw : (fun σ : Fin N → Bool ↦ ∏ e : Interaction M N,
        (1 + (|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e) * walshChar e.1 σ)) =
      fun σ ↦ ∏ e : Interaction M N,
        (1 + ((|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e)) * walshChar e.1 σ) := by
    ext σ; rfl
  rw [hrw, tiltedSpinExpect_prod_one_add_eq_sum_clusterWeight]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [clusterWeight_def, clusterEdgeProd_def, Finset.prod_mul_distrib, walshChar_def, mul_assoc]

/-- Direct cluster-product expansion of `inflatedSignFn`:
$$f(\epsilon) = \sum_{\Gamma \subseteq \mathcal E_N} (\tanh h)^{|\partial \Gamma|}
  \prod_{e \in \Gamma} \frac{|\omega_e| \epsilon_e}{\theta}.$$ -/
theorem inflatedSignFn_eq_sum_cluster (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) :
    inflatedSignFn M N β₀ β h J ε =
      ∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (oddVertices Γ).card *
          ∏ e ∈ Γ, (|edgeWeight M N β J e| * boolSign (ε e) / tempRatio M β₀) := by
  rw [inflatedSignFn_eq_sum_walshChar]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [mul_assoc, walshChar_def, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- On `boundedCouplingEvent M N (lowerTailCutoff M β₀)`, every factor
$1 + \frac{|\omega_e|}{\theta} \epsilon_e \sigma_e$ in `inflatedSignFn` is at least $1 / 2$. -/
lemma one_half_le_inflatedSignFn_factor {M : MixedSpinOrders} {N : ℕ} {β₀ β : ℝ}
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀))
    (ε : Interaction M N → Bool) (σ : Fin N → Bool) (e : Interaction M N) :
    1 / 2 ≤ 1 + (|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e) * walshChar e.1 σ := by
  obtain ⟨hθ0, _⟩ := tempRatio_mem_Ioo hβ₀ hsq
  have hw := abs_edgeWeight_le_of_mem_boundedCouplingEvent hβ₀ hsq hβ0 hβ hJ e
  have hdiv : |edgeWeight M N β J e| / tempRatio M β₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hθ0]; linarith
  have habs_term : |(|edgeWeight M N β J e| / tempRatio M β₀) * boolSign (ε e) * walshChar e.1 σ| ≤
      1 / 2 := by
    rw [abs_mul, abs_mul, abs_boolSign, abs_walshChar, mul_one, mul_one,
      abs_of_nonneg (by positivity)]
    exact hdiv
  linarith [(abs_le.mp habs_term).1]

/-- Strict positivity $f(\epsilon) > 0$ of `inflatedSignFn` on
`boundedCouplingEvent M N (lowerTailCutoff M β₀)`. -/
theorem inflatedSignFn_pos_of_mem_boundedCouplingEvent {M : MixedSpinOrders} {N : ℕ}
    {β₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀))
    (ε : Interaction M N → Bool) :
    0 < inflatedSignFn M N β₀ β h J ε := by
  rw [inflatedSignFn_def, tiltedSpinExpect_def]
  have hch_pos : 0 < 1 / (2 * Real.cosh h) ^ N := by have := Real.cosh_pos h; positivity
  refine mul_pos hch_pos (Finset.sum_pos (fun σ _ ↦ mul_pos (Real.exp_pos _) ?_)
    ⟨fun _ ↦ false, Finset.mem_univ _⟩)
  refine Finset.prod_pos fun e _ ↦ ?_
  linarith [one_half_le_inflatedSignFn_factor hβ₀ hsq hβ0 hβ hJ ε σ e]

/-- Uniform expectation of `inflatedSignFn` over the coupling signs equals $1$:
$\mathbb E_\epsilon[f] = 1$. -/
@[simp]
theorem cubeExpect_inflatedSignFn (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) :
    cubeExpect (inflatedSignFn M N β₀ β h J) = 1 := by
  rw [show inflatedSignFn M N β₀ β h J = fun ε ↦ ∑ Γ : Finset (Interaction M N),
      (Real.tanh h ^ (oddVertices Γ).card *
        ∏ e ∈ Γ, (|edgeWeight M N β J e| / tempRatio M β₀)) * walshChar Γ ε from
    funext (inflatedSignFn_eq_sum_walshChar M N β₀ β h J)]
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_smul, cubeExpect_walshChar]
  rw [Finset.sum_eq_single (∅ : Finset (Interaction M N))]
  · simp
  · intro Γ _ hΓ
    simp [Finset.nonempty_iff_ne_empty.mpr hΓ]
  · intro h0
    exact absurd (Finset.mem_univ ∅) h0

private lemma tanh_abs_eq_abs_tanh (x : ℝ) : Real.tanh |x| = |Real.tanh x| := by
  have h0 : Real.tanh 0 = 0 := Real.tanh_zero
  rcases le_total 0 x with hx | hx
  · have ht : 0 ≤ Real.tanh x := h0 ▸ monotone_tanh_real hx
    rw [abs_of_nonneg hx, abs_of_nonneg ht]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have ht : 0 ≤ Real.tanh (-x) := h0 ▸ monotone_tanh_real hnx
    have ht' : Real.tanh x ≤ 0 := by rw [Real.tanh_neg] at ht; linarith
    rw [abs_of_nonpos hx, abs_of_nonpos ht', Real.tanh_neg]

private lemma edgeWeight_signAbs_eq {M : MixedSpinOrders} {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) (e : Interaction M N) :
    edgeWeight M N β (fun e' ↦ boolSign (ε e') * |J e'|) e =
      boolSign (ε e) * |edgeWeight M N β J e| := by
  have hN_pos : 0 < (N : ℝ) := interaction_pos_N e
  set s : ℝ := (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
  have ha_pos : 0 < M.coeff e.1.card := M.coeff_pos e.1.card e.2
  have hu_nn : 0 ≤ β * M.coeff e.1.card / s := by positivity
  have harg : scaledCoupling M N β (fun e' ↦ boolSign (ε e') * |J e'|) e =
      boolSign (ε e) * |scaledCoupling M N β J e| := by
    rw [scaledCoupling_apply, scaledCoupling_apply,
      show β * M.coeff e.1.card * J e / s = (β * M.coeff e.1.card / s) * J e by ring,
      abs_mul, abs_of_nonneg hu_nn]
    ring
  rw [edgeWeight_apply, edgeWeight_apply, harg]
  cases ε e
  · simp [boolSign_false, tanh_abs_eq_abs_tanh]
  · simp [boolSign_true, Real.tanh_neg, tanh_abs_eq_abs_tanh]

/-- Noise-average identity $(\mathsf N_\theta f)(\epsilon) = \widehat Z_N(\epsilon \odot |J|)$ for
$\beta \ge 0$ and $\beta_0 \in (0, \beta_{\mathrm f})$. -/
theorem noiseOp_inflatedSignFn {M : MixedSpinOrders} {N : ℕ} {β₀ β h : ℝ}
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hβ0 : 0 ≤ β)
    (J : Interaction M N → ℝ) (ε : Interaction M N → Bool) :
    noiseOp (tempRatio M β₀) (inflatedSignFn M N β₀ β h J) ε =
      normPartitionFn M N β h (fun e ↦ boolSign (ε e) * |J e|) := by
  obtain ⟨hθ0, _⟩ := tempRatio_mem_Ioo hβ₀ hsq
  rw [show inflatedSignFn M N β₀ β h J = fun ε' ↦ ∑ Γ : Finset (Interaction M N),
      (Real.tanh h ^ (oddVertices Γ).card *
        ∏ e ∈ Γ, (|edgeWeight M N β J e| / tempRatio M β₀)) * walshChar Γ ε' from
    funext (inflatedSignFn_eq_sum_walshChar M N β₀ β h J)]
  rw [congrFun (noiseOp_sum (tempRatio M β₀) Finset.univ _) ε,
    normPartitionFn_eq_sum_clusterWeight]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [congrFun (noiseOp_smul _ _ _) ε, noiseOp_sign_monomial, clusterWeight_def,
    clusterEdgeProd_def, walshChar_def]
  have hprod : (∏ e ∈ Γ, (|edgeWeight M N β J e| / tempRatio M β₀)) *
      ((tempRatio M β₀) ^ Γ.card * ∏ e ∈ Γ, boolSign (ε e)) =
      ∏ e ∈ Γ, edgeWeight M N β (fun e' ↦ boolSign (ε e') * |J e'|) e := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [edgeWeight_signAbs_eq hβ0 J ε e, ← mul_assoc, div_mul_cancel₀ _ hθ0.ne', mul_comm]
  rw [mul_assoc, hprod]

/-- Conditional second moment of `inflatedSignFn` over the coupling signs:
$$\mathbb E_\epsilon[f^2] = \sum_{\Gamma \subseteq \mathcal E_N}
  (\tanh h)^{2|\partial \Gamma|} \prod_{e \in \Gamma} \frac{|\omega_e|^2}{\theta^2}.$$ -/
theorem cubeExpect_inflatedSignFn_sq (M : MixedSpinOrders) (N : ℕ) (β₀ β h : ℝ)
    (J : Interaction M N → ℝ) :
    cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h J ε) ^ 2) =
      ∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, (|edgeWeight M N β J e| ^ 2 / (tempRatio M β₀) ^ 2) := by
  let c : Finset (Interaction M N) → ℝ := fun Γ ↦
    Real.tanh h ^ (oddVertices Γ).card *
      ∏ e ∈ Γ, (|edgeWeight M N β J e| / tempRatio M β₀)
  have hf : inflatedSignFn M N β₀ β h J = fun ε ↦ ∑ Γ : Finset (Interaction M N),
      c Γ * walshChar Γ ε := funext (inflatedSignFn_eq_sum_walshChar M N β₀ β h J)
  have hinner : cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h J ε) ^ 2) =
      cubeInner (inflatedSignFn M N β₀ β h J) (inflatedSignFn M N β₀ β h J) := by
    simp only [cubeInner_def, sq]
  rw [hinner, hf, cubeInner_sum_left]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [cubeInner_sum_right]
  simp_rw [cubeInner_smul_left, cubeInner_smul_right, cubeInner_walshChar]
  rw [Finset.sum_eq_single Γ (fun Γ' _ hne ↦ by simp [Ne.symm hne])
    (fun h0 ↦ absurd (Finset.mem_univ Γ) h0)]
  simp only [↓reduceIte, mul_one, c]
  rw [mul_mul_mul_comm, ← pow_add, ← two_mul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Conditional negative-moment inequality on `boundedCouplingEvent M N (lowerTailCutoff M β₀)`:
$\mathbb E_\epsilon\bigl[\widehat Z_N(\epsilon \odot |J|)^{-s}\bigr] \le \mathbb E_\epsilon[f^2]$.
-/
theorem cubeExpect_normPartitionFn_signAbs_neg_rpow_le {M : MixedSpinOrders} {N : ℕ}
    {β₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀)) :
    cubeExpect (fun ε ↦
        (normPartitionFn M N β h (fun e ↦ boolSign (ε e) * |J e|)) ^ (-lowerTailExp M β₀)) ≤
      cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h J ε) ^ 2) := by
  have hnois : (fun ε ↦
        (normPartitionFn M N β h (fun e ↦ boolSign (ε e) * |J e|)) ^ (-lowerTailExp M β₀)) =
      fun ε ↦ (noiseOp (tempRatio M β₀) (inflatedSignFn M N β₀ β h J) ε) ^ (-lowerTailExp M β₀) :=
    funext fun ε ↦ by rw [noiseOp_inflatedSignFn hβ₀ hsq hβ0 J ε]
  rw [hnois]
  exact cubeExpect_noiseOp_tempRatio_neg_lowerTailExp_le M N hβ₀ hsq
    (inflatedSignFn_pos_of_mem_boundedCouplingEvent hβ₀ hsq hβ0 hβ hJ)
    (cubeExpect_inflatedSignFn M N β₀ β h J)

private lemma measurable_normPartitionFn (M : MixedSpinOrders) (N : ℕ) (β h : ℝ) :
    Measurable (normPartitionFn M N β h) := by
  have hcont_tanh : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  rw [funext (normPartitionFn_eq_sum_clusterWeight M N β h)]
  refine Finset.measurable_sum _ fun Γ _ ↦ ?_
  simp only [clusterWeight_def, clusterEdgeProd_def, edgeWeight_apply, scaledCoupling_apply]
  refine measurable_const.mul (Finset.measurable_prod Γ fun e _ ↦ ?_)
  exact (hcont_tanh.comp
    ((continuous_const.mul continuous_id).div_const _)).measurable.comp (measurable_pi_apply e)

private lemma one_half_pow_le_normPartitionFn_of_mem {M : MixedSpinOrders} {N : ℕ}
    {β₀ β : ℝ} (h : ℝ) (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {J : Interaction M N → ℝ}
    (hJ : J ∈ boundedCouplingEvent M N (lowerTailCutoff M β₀)) :
    (1 / 2 : ℝ) ^ Fintype.card (Interaction M N) ≤ normPartitionFn M N β h J := by
  obtain ⟨_, hθ1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  rw [normPartitionFn_eq_tiltedSpinExpect]
  have h1 : tiltedSpinExpect N h (fun _ ↦ (1 : ℝ)) = 1 := by
    simpa using tiltedSpinExpect_walshChar_prod (M := M) N h ∅
  have hconst : (1 / 2 : ℝ) ^ Fintype.card (Interaction M N) =
      tiltedSpinExpect N h (fun _ ↦ (1 / 2 : ℝ) ^ Fintype.card (Interaction M N)) := by
    have hmul := tiltedSpinExpect_const_mul N h ((1 / 2 : ℝ) ^ Fintype.card (Interaction M N))
      (fun _ ↦ (1 : ℝ))
    simp only [mul_one, h1] at hmul
    exact hmul.symm
  rw [hconst]
  refine tiltedSpinExpect_mono fun σ ↦ ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun e _ ↦ ?_
  have hw := abs_edgeWeight_le_of_mem_boundedCouplingEvent hβ₀ hsq hβ0 hβ hJ e
  have habs : |edgeWeight M N β J e * walshChar e.1 σ| ≤ 1 / 2 := by
    rw [abs_mul, abs_walshChar, mul_one]
    linarith
  linarith [(abs_le.mp habs).1]

private lemma integrable_indicator_normPartitionFn_neg_rpow (M : MixedSpinOrders) (N : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) :
    Integrable (fun ω ↦ (boundedCouplingEvent M N (lowerTailCutoff M β₀)).indicator
      (fun y ↦ (normPartitionFn M N β h y) ^ (-lowerTailExp M β₀)) (J ω)) P := by
  have _ := hJ.isProb
  set B : Set (Interaction M N → ℝ) := boundedCouplingEvent M N (lowerTailCutoff M β₀)
  set s : ℝ := lowerTailExp M β₀
  have hs_pos : 0 < s := lowerTailExp_pos hβ₀ hsq
  set K : ℝ := ((1 / 2 : ℝ) ^ Fintype.card (Interaction M N)) ^ (-s)
  have hG_meas : Measurable (B.indicator fun y ↦ (normPartitionFn M N β h y) ^ (-s)) :=
    ((measurable_normPartitionFn M N β h).pow_const (-s)).indicator
      (measurableSet_boundedCouplingEvent M N (lowerTailCutoff M β₀))
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
  refine (integrable_const K).mono' (hG_meas.comp hJ_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hmem : J ω ∈ B
  · simp only [Set.indicator_of_mem hmem]
    have hlo := one_half_pow_le_normPartitionFn_of_mem h hβ₀ hsq hβ0 hβ hmem
    have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card (Interaction M N) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (normPartitionFn_pos M N β h (J ω)).le _)]
    exact Real.rpow_le_rpow_of_nonpos hpos_half hlo (neg_nonpos.mpr hs_pos.le)
  · simp only [Set.indicator_of_notMem hmem, norm_zero]
    exact Real.rpow_nonneg (by positivity) _

/-- Disorder expectation of the conditional second moment of `inflatedSignFn`:
$$\mathbb E\bigl[\mathbb E_\epsilon[f^2]\bigr] = \sum_{\Gamma \subseteq \mathcal E_N}
  (\tanh h)^{2|\partial \Gamma|} \prod_{e \in \Gamma} \frac{r_{N, |e|}}{\theta^2}.$$ -/
theorem integral_cubeExpect_inflatedSignFn_sq_eq (M : MixedSpinOrders) (N : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J) (β₀ β h : ℝ) :
    ∫ ω, cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h (J ω) ε) ^ 2) ∂P =
      ∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, (edgeSecondMoment M μ N β e.1.card / (tempRatio M β₀) ^ 2) := by
  have _ := hJ.isProb
  have hcont_tanh : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
  let term : Finset (Interaction M N) → Ω → ℝ := fun Γ ω ↦
    (Real.tanh h ^ (2 * (oddVertices Γ).card) * (((tempRatio M β₀) ^ 2) ^ Γ.card)⁻¹) *
      (clusterEdgeProd (edgeWeight M N β (J ω)) Γ * clusterEdgeProd (edgeWeight M N β (J ω)) Γ)
  have hrw : ∀ ω : Ω, cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h (J ω) ε) ^ 2) =
      ∑ Γ : Finset (Interaction M N), term Γ ω := by
    intro ω
    rw [cubeExpect_inflatedSignFn_sq]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    dsimp [term]
    rw [clusterEdgeProd_def, ← Finset.prod_mul_distrib,
      show (∏ e ∈ Γ, (|edgeWeight M N β (J ω) e| ^ 2 / (tempRatio M β₀) ^ 2)) =
        (∏ e ∈ Γ, edgeWeight M N β (J ω) e * edgeWeight M N β (J ω) e) /
          ∏ _e ∈ Γ, (tempRatio M β₀) ^ 2 by
        rw [Finset.prod_div_distrib]; congr 1
        exact Finset.prod_congr rfl fun e _ ↦ by rw [sq_abs, sq],
      Finset.prod_const, div_eq_mul_inv]
    ring
  have hterm_int : ∀ Γ : Finset (Interaction M N), Integrable (term Γ) P := by
    intro Γ
    set C : ℝ := |Real.tanh h ^ (2 * (oddVertices Γ).card) * (((tempRatio M β₀) ^ 2) ^ Γ.card)⁻¹|
    have hprod_meas : Measurable (fun ω ↦ clusterEdgeProd (edgeWeight M N β (J ω)) Γ) := by
      simp only [clusterEdgeProd_def, edgeWeight_apply, scaledCoupling_apply]
      refine Finset.measurable_prod Γ fun e _ ↦ ?_
      exact (hcont_tanh.comp
        ((continuous_const.mul continuous_id).div_const _)).measurable.comp (hJ.measurable_entry e)
    have hasm : AEStronglyMeasurable (term Γ) P :=
      (measurable_const.mul (hprod_meas.mul hprod_meas)).aestronglyMeasurable
    refine (integrable_const C).mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [term]
    rw [abs_mul, abs_mul (clusterEdgeProd _ _) (clusterEdgeProd _ _)]
    have hb : |clusterEdgeProd (edgeWeight M N β (J ω)) Γ| ≤ 1 := by
      rw [clusterEdgeProd_def, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
        rw [edgeWeight_apply]; exact (abs_tanh_le_abs_and_lt_one _).2.le
    have hb2 : |clusterEdgeProd (edgeWeight M N β (J ω)) Γ| *
        |clusterEdgeProd (edgeWeight M N β (J ω)) Γ| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) hb).trans hb
    exact mul_le_of_le_one_right (abs_nonneg _) hb2
  simp_rw [hrw]
  rw [integral_finsetSum _ fun Γ _ ↦ hterm_int Γ]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  dsimp [term]
  rw [integral_const_mul, integral_clusterEdgeProd_mul M N hJ β Γ Γ]
  simp only [↓reduceIte]
  rw [Finset.prod_div_distrib, Finset.prod_const, div_eq_mul_inv]
  ring

/-- Truncated negative-moment bound on `boundedCouplingEvent` in the weak-field subcritical regime:
$\mathbb E\bigl[\widehat Z_N^{-s} \mathbf 1_{\mathcal B_N}\bigr] \le C_+$. -/
theorem integral_indicator_normPartitionFn_neg_rpow_le (M : MixedSpinOrders)
    {N : ℕ} (hN : M.maxOrder ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) :
    ∫ ω, (boundedCouplingEvent M N (lowerTailCutoff M β₀)).indicator
        (fun y ↦ (normPartitionFn M N β h y) ^ (-lowerTailExp M β₀)) (J ω) ∂P ≤
      massBoundConst M β₀ ρ₀ := by
  have _ := hJ.isProb
  obtain ⟨hθ0, _⟩ := tempRatio_mem_Ioo hr.beta0_pos hr.beta0_sq_lt
  have hN1 : 1 ≤ N := by have := M.two_le_maxOrder.trans hN; omega
  set B : Set (Interaction M N → ℝ) := boundedCouplingEvent M N (lowerTailCutoff M β₀)
  set s : ℝ := lowerTailExp M β₀
  let G : (Interaction M N → ℝ) → ℝ :=
    B.indicator fun y ↦ (normPartitionFn M N β h y) ^ (-s)
  have hG_meas : Measurable G :=
    ((measurable_normPartitionFn M N β h).pow_const (-s)).indicator
      (measurableSet_boundedCouplingEvent M N (lowerTailCutoff M β₀))
  have hG_int : Integrable (fun ω ↦ G (J ω)) P :=
    integrable_indicator_normPartitionFn_neg_rpow M N hJ hr.beta0_pos hr.beta0_sq_lt
      hr.beta_nonneg hr.beta_le
  rw [show (∫ ω, B.indicator (fun y ↦ (normPartitionFn M N β h y) ^ (-s)) (J ω) ∂P) =
      ∫ ω, G (J ω) ∂P from rfl,
    integral_disorder_eq_integral_cubeExpect_signAbs M N hJ hG_meas hG_int]
  have hpt : ∀ ω : Ω, cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |J ω e|)) ≤
      cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h (J ω) ε) ^ 2) := by
    intro ω
    by_cases hmem : J ω ∈ B
    · have hind : (fun ε : Interaction M N → Bool ↦ G (fun e ↦ boolSign (ε e) * |J ω e|)) =
          fun ε ↦ (normPartitionFn M N β h (fun e ↦ boolSign (ε e) * |J ω e|)) ^ (-s) := by
        ext ε
        have hmem' : (fun e ↦ boolSign (ε e) * |J ω e|) ∈ B :=
          (signAbs_mem_boundedCouplingEvent_iff M N (lowerTailCutoff M β₀) (J ω) ε).mpr hmem
        exact Set.indicator_of_mem hmem' _
      rw [hind]
      exact cubeExpect_normPartitionFn_signAbs_neg_rpow_le hr.beta0_pos hr.beta0_sq_lt
        hr.beta_nonneg hr.beta_le hmem
    · have hind : (fun ε : Interaction M N → Bool ↦ G (fun e ↦ boolSign (ε e) * |J ω e|)) = 0 := by
        ext ε
        have hmem' : (fun e ↦ boolSign (ε e) * |J ω e|) ∉ B := fun hm ↦
          hmem ((signAbs_mem_boundedCouplingEvent_iff M N (lowerTailCutoff M β₀) (J ω) ε).mp hm)
        exact Set.indicator_of_notMem hmem' _
      rw [hind, cubeExpect_zero]
      exact cubeExpect_nonneg fun _ ↦ sq_nonneg _
  have hf2_int : Integrable (fun ω ↦
      cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h (J ω) ε) ^ 2)) P := by
    have hcont_tanh : Continuous Real.tanh := by
      rw [funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    have hrw : (fun ω ↦ cubeExpect (fun ε ↦ (inflatedSignFn M N β₀ β h (J ω) ε) ^ 2)) =
        fun ω ↦ ∑ Γ : Finset (Interaction M N),
          Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, (|edgeWeight M N β (J ω) e| ^ 2 / (tempRatio M β₀) ^ 2) :=
      funext fun ω ↦ cubeExpect_inflatedSignFn_sq M N β₀ β h (J ω)
    rw [hrw]
    refine integrable_finsetSum _ fun Γ _ ↦ ?_
    set C : ℝ := |Real.tanh h ^ (2 * (oddVertices Γ).card)| * ((1 / (tempRatio M β₀) ^ 2) ^ Γ.card)
    have hmeas : Measurable (fun ω ↦ Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ∏ e ∈ Γ, (|edgeWeight M N β (J ω) e| ^ 2 / (tempRatio M β₀) ^ 2)) := by
      refine measurable_const.mul (Finset.measurable_prod Γ fun e _ ↦ ?_)
      simp only [edgeWeight_apply, scaledCoupling_apply]
      exact (((continuous_abs.comp (hcont_tanh.comp
        ((continuous_const.mul continuous_id).div_const _))).pow 2).div_const _).measurable.comp
        (hJ.measurable_entry e)
    refine (integrable_const C).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hlt := (abs_tanh_le_abs_and_lt_one (scaledCoupling M N β (J ω) e)).2
    rw [edgeWeight_apply]
    nlinarith [abs_nonneg (Real.tanh (scaledCoupling M N β (J ω) e))]
  have hce_int : Integrable (fun ω ↦
      cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |J ω e|))) P := by
    have hG_meas_ce : Measurable (fun y : Interaction M N → ℝ ↦
        cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |y e|))) := by
      simp only [cubeExpect_def, div_eq_mul_inv]
      refine (Finset.measurable_sum _ fun ε _ ↦ ?_).mul_const _
      refine hG_meas.comp (measurable_pi_iff.mpr fun e ↦ ?_)
      exact measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply e))
    have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
    refine hf2_int.mono' (hG_meas_ce.comp hJ_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ cubeExpect (fun ε ↦ G (fun e ↦ boolSign (ε e) * |J ω e|)) :=
      cubeExpect_nonneg fun ε ↦ Set.indicator_nonneg
        (fun y _ ↦ Real.rpow_nonneg (normPartitionFn_pos M N β h y).le _) _
    rw [Real.norm_of_nonneg hnn]
    exact hpt ω
  refine (integral_mono hce_int hf2_int hpt).trans ?_
  rw [integral_cubeExpect_inflatedSignFn_sq_eq M N hJ β₀ β h]
  refine (Finset.sum_le_sum fun Γ _ ↦ ?_).trans
    (sum_compEdgeMass_le_massBoundConst M hr.beta0_pos hr.beta0_sq_lt hN hr.abs_h_le)
  have htanh_nn : 0 ≤ Real.tanh h ^ (2 * (oddVertices Γ).card) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun e _ ↦ div_nonneg (edgeSecondMoment_nonneg M μ N β e.1.card)
      (sq_nonneg _)) fun e _ ↦ ?_) htanh_nn
  rw [div_le_iff₀ (sq_pos_of_pos hθ0), mul_comm]
  exact edgeSecondMoment_le_tempRatio_sq_mul_compEdgeMass M hJ.law_symm_unit hN1
    hr.beta0_pos hr.beta_nonneg hr.beta_le (M.two_le_order e.1.card e.2)

/-- Lower-tail bound for the normalized partition function $\widehat Z_N$ in the weak-field
subcritical regime: for every $N \ge P$, $\beta \in [0, \beta_0]$, $|h| \le \rho_0 N^{-1/4}$, and
$z > 0$,
$$\mathbb P(\widehat Z_N < z) \le C_+ z^s + \tau_N.$$ -/
theorem prob_normPartitionFn_lt_le (M : MixedSpinOrders) {N : ℕ} (hN : M.maxOrder ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ ρ₀ β h : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) {z : ℝ} (hz : 0 < z) :
    (P { ω | normPartitionFn M N β h (J ω) < z }).toReal ≤
      massBoundConst M β₀ ρ₀ * z ^ lowerTailExp M β₀ +
        disorderTailProb M μ N (lowerTailCutoff M β₀) := by
  have _ := hJ.isProb
  set B : Set (Interaction M N → ℝ) := boundedCouplingEvent M N (lowerTailCutoff M β₀)
  set s : ℝ := lowerTailExp M β₀
  have hs_pos : 0 < s := lowerTailExp_pos hr.beta0_pos hr.beta0_sq_lt
  set A : Set Ω := { ω | normPartitionFn M N β h (J ω) < z }
  set Bω : Set Ω := { ω | J ω ∈ B }
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
  have hBω_meas : MeasurableSet Bω :=
    hJ_meas (measurableSet_boundedCouplingEvent M N (lowerTailCutoff M β₀))
  have hA_meas : MeasurableSet A :=
    ((measurable_normPartitionFn M N β h).comp hJ_meas) measurableSet_Iio
  have hBA_meas : MeasurableSet (Bω ∩ A) := hBω_meas.inter hA_meas
  have hsub : A ⊆ Bωᶜ ∪ (Bω ∩ A) := fun ω hω ↦ by
    by_cases hmem : ω ∈ Bω
    · exact Or.inr ⟨hmem, hω⟩
    · exact Or.inl hmem
  have hprob_split : (P A).toReal ≤ (P Bωᶜ).toReal + (P (Bω ∩ A)).toReal := by
    have henn : P A ≤ P Bωᶜ + P (Bω ∩ A) :=
      (measure_mono hsub).trans (measure_union_le Bωᶜ (Bω ∩ A))
    have hfin : P Bωᶜ + P (Bω ∩ A) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top P Bωᶜ, measure_ne_top P (Bω ∩ A)⟩
    exact (ENNReal.toReal_mono hfin henn).trans_eq
      (ENNReal.toReal_add (measure_ne_top P Bωᶜ) (measure_ne_top P (Bω ∩ A)))
  have hcompl : (P Bωᶜ).toReal ≤ disorderTailProb M μ N (lowerTailCutoff M β₀) :=
    prob_compl_boundedCouplingEvent_le M N (lowerTailCutoff M β₀) hJ
  have hmarkov : z ^ (-s) * (P (Bω ∩ A)).toReal ≤ massBoundConst M β₀ ρ₀ := by
    have hind_int : Integrable (fun ω ↦ z ^ (-s) * (Bω ∩ A).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hBA_meas).const_mul (z ^ (-s))
    have hrhs_int : Integrable (fun ω ↦ B.indicator
        (fun y ↦ (normPartitionFn M N β h y) ^ (-s)) (J ω)) P :=
      integrable_indicator_normPartitionFn_neg_rpow M N hJ hr.beta0_pos hr.beta0_sq_lt
        hr.beta_nonneg hr.beta_le
    have hpt : ∀ ω : Ω, z ^ (-s) * (Bω ∩ A).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        B.indicator (fun y ↦ (normPartitionFn M N β h y) ^ (-s)) (J ω) := by
      intro ω
      by_cases hω : ω ∈ Bω ∩ A
      · have hmemB : J ω ∈ B := hω.1
        have hltz : normPartitionFn M N β h (J ω) < z := hω.2
        simp only [Set.indicator_of_mem hω, mul_one, Set.indicator_of_mem hmemB]
        exact Real.rpow_le_rpow_of_nonpos (normPartitionFn_pos M N β h (J ω))
          (le_of_lt hltz) (neg_nonpos.mpr hs_pos.le)
      · simp only [Set.indicator_of_notMem hω, mul_zero]
        exact Set.indicator_nonneg
          (fun y _ ↦ Real.rpow_nonneg (normPartitionFn_pos M N β h y).le _) (J ω)
    have hint_le : (∫ ω, z ^ (-s) * (Bω ∩ A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) ≤
        ∫ ω, B.indicator (fun y ↦ (normPartitionFn M N β h y) ^ (-s)) (J ω) ∂P :=
      integral_mono hind_int hrhs_int hpt
    have hlhs_eval : (∫ ω, z ^ (-s) * (Bω ∩ A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        z ^ (-s) * (P (Bω ∩ A)).toReal := by
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) hBA_meas, Measure.real_def,
        smul_eq_mul, mul_one]
    rw [hlhs_eval] at hint_le
    exact hint_le.trans (integral_indicator_normPartitionFn_neg_rpow_le M hN hJ hr)
  have hBA_bound : (P (Bω ∩ A)).toReal ≤ massBoundConst M β₀ ρ₀ * z ^ s := by
    have hz_pos : 0 < z ^ s := Real.rpow_pos_of_pos hz s
    have hmul := mul_le_mul_of_nonneg_right hmarkov hz_pos.le
    have hcancel : z ^ (-s) * (P (Bω ∩ A)).toReal * z ^ s = (P (Bω ∩ A)).toReal := by
      calc z ^ (-s) * (P (Bω ∩ A)).toReal * z ^ s
          = (z ^ (-s) * z ^ s) * (P (Bω ∩ A)).toReal := by ring
        _ = (P (Bω ∩ A)).toReal := by
            rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  linarith [hprob_split, hcompl, hBA_bound]

/-- Concrete specialization of `prob_normPartitionFn_lt_le` to the Sherrington–Kirkpatrick model
with standard Gaussian i.i.d. disorder at $\beta_0 = 1 / 2$ and $\rho_0 = 1$, witnessing joint
non-vacuity of all standing hypotheses for every $N \ge 2$. -/
theorem prob_normPartitionFn_lt_le_sk_gaussian {N : ℕ} (hN : 2 ≤ N)
    {β h z : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (hh : |h| ≤ (N : ℝ) ^ (-(1 / 4 : ℝ))) (hz : 0 < z) :
    ((Measure.pi (fun _ : Interaction skOrders N ↦ gaussianReal 0 1))
        { ω | normPartitionFn skOrders N β h ω < z }).toReal ≤
      massBoundConst skOrders (1 / 2) 1 * z ^ lowerTailExp skOrders (1 / 2) +
        disorderTailProb skOrders (gaussianReal 0 1) N (lowerTailCutoff skOrders (1 / 2)) := by
  have hmax : skOrders.maxOrder ≤ N := by
    rwa [MixedSpinOrders.maxOrder_eq_two_of_isSK skOrders_isSK]
  have hJ := isIIDDisorder_pi skOrders N isSymmetricUnitVariance_gaussianReal
  have hr : InWeakFieldRegime skOrders (1 / 2) 1 N β h := by
    rw [inWeakFieldRegime_iff, skOrders_secondMomentThresholdSq, one_mul]
    exact ⟨by norm_num, by norm_num, by norm_num, hβ0, hβ, hh⟩
  exact prob_normPartitionFn_lt_le skOrders hmax hJ hr hz

end LowerTailProof

end Papers.arxiv_2610_37630
