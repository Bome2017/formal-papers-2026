module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-per-Intelligence Part
   II: Algorithmic Catalysis", arXiv:2604.20897 (v2), https://arxiv.org/abs/2604.20897v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20897.Defs

/-!
# Algorithmic Catalysis Framework and Substrate Monotonicity (`arXiv:2604.20897v2`)

This module establishes the foundational inequalities of Sections 2 and 3 of Elija Perrier,
*"Watts-per-Intelligence Part II: Algorithmic Catalysis"* (`arXiv:2604.20897v2`):

- **Section 2**: Landauer floor on the watts-per-intelligence ratio
  (Equation (2)) and the matched-overhead ratio identity
  $\WPI^{\downarrow}(\Sys_{\mathrm{cat}}) / \WPI^{\downarrow}(\Sys_0) = 1 / \Gamma$.
- **Section 3**: Logarithmic operation barrier reduction
  $\Barrier(\Sys_0, \Task) - \Barrier(\Sys_1, \Task) = \log_2 \Gamma(\Task)$ (Definition 1),
  exact zero-reconfiguration characterization and structural-information
  properties of `IsAlgorithmicCatalyst` (Definition 2), and **Lemma 1**
  (`\label{lem:monotone}`, Substrate monotonicity).

## Main declarations

- `Papers.arxiv_2604_20897.weightedIntelligence_nonneg`,
  `Papers.arxiv_2604_20897.weightedIntelligence_le_sum_weights`: bounds on finite-task
  Legg–Hutter intelligence.
- `Papers.arxiv_2604_20897.wpiLandauerFloor_le_wpiRatio`: Equation (2),
  $\WPI^{\downarrow}(\Sys, \Task) \le \WPI(\Sys, \Task)$.
- `Papers.arxiv_2604_20897.wpiLandauerFloor_ratio_eq_inv_speedup`,
  `Papers.arxiv_2604_20897.IsAlgorithmicCatalyst.wpiLandauerFloor_ratio`: matched-overhead
  catalytic WPI floor ratio $1 / \Gamma(\Task)$.
- `Papers.arxiv_2604_20897.operationBarrier_sub_eq_logb_speedup`,
  `Papers.arxiv_2604_20897.HasPathwayOpening.operationBarrier_lt`: Definition 1 barrier reduction.
- `Papers.arxiv_2604_20897.HasBoundedReconfiguration.zero_iff`,
  `Papers.arxiv_2604_20897.HasStructuralSelectivity.eta_le_prefixMutualInfoReal`,
  `Papers.arxiv_2604_20897.HasStructuralSelectivity.eventually_speedup_gt`: structural
  properties of Definition 2.
- `Papers.arxiv_2604_20897.refinesSubstrate_refl`,
  `Papers.arxiv_2604_20897.refinesSubstrate_trans`,
  `Papers.arxiv_2604_20897.prefixComplexityCond_le_of_refinesSubstrate`,
  `Papers.arxiv_2604_20897.substrate_monotonicity`,
  `Papers.arxiv_2604_20897.substrate_monotonicity_eta`: Lemma 1.
-/

public section

namespace Papers.arxiv_2604_20897

open Computability Filter
open scoped KolmogorovComplexity

/-! ### Section 1: Watts-per-Intelligence Floor & Ratio Identities -/

section WattsPerIntelligence

/-- Non-negativity of the finite-task Legg–Hutter intelligence score when weights and performance
scores are non-negative (`samplepaper.tex` lines 117–120). -/
theorem weightedIntelligence_nonneg {ι : Type*} (s : Finset ι) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i) :
    0 ≤ weightedIntelligence s w p := by
  rw [weightedIntelligence_def]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hp i hi)

/-- Upper bound $\IntOp(\Sys, \Task) \le \sum_{i \in s} w_i$ when $w_i \ge 0$ and $p_i \le 1$
(`samplepaper.tex` lines 117–120). -/
theorem weightedIntelligence_le_sum_weights {ι : Type*} (s : Finset ι) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, p i ≤ 1) :
    weightedIntelligence s w p ≤ ∑ i ∈ s, w i := by
  rw [weightedIntelligence_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc w i * p i ≤ w i * 1 := mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)
    _ = w i := mul_one (w i)

/-- **Equation (2)**: under the substrate energy floor
$E(\Sys, \Task) \ge \Fover(\Hw_{\mathrm{exec}}) \Nop(\Sys, \Task) \Erasure$
(Equation (1)), positive horizon $\tau > 0$, and positive intelligence
score $I > 0$, the Landauer floor bounds the watts-per-intelligence ratio from below:
$$\WPI^{\downarrow}(\Sys, \Task) \le \WPI(\Sys, \Task).$$ -/
theorem wpiLandauerFloor_le_wpiRatio (H : Substrate) {E N c τ I : ℝ}
    (hFloor : energyFloor H N c ≤ E) (hτ : 0 < τ) (hI : 0 < I) :
    wpiLandauerFloor H N c τ I ≤ wpiRatio E τ I := by
  rw [wpiLandauerFloor_def, wpiRatio_eq_div_mul]
  rw [energyFloor_def] at hFloor
  exact div_le_div_of_nonneg_right hFloor (le_of_lt (mul_pos hτ hI))

/-- Matched-overhead catalytic WPI floor ratio (`samplepaper.tex` lines 267–269):
at matched execution-substrate overhead $\Fover(\Hw_{\mathrm{exec,cat}}) =
\Fover(\Hw_{\mathrm{exec},0})$, matched positive intelligence score, positive horizon $\tau > 0$,
and positive Landauer cost $c > 0$,
$$\frac{\WPI^{\downarrow}(\Sys_{\mathrm{cat}}, \Task)}{\WPI^{\downarrow}(\Sys_0, \Task)}
  = \frac{1}{\Gamma(\Task)}.$$ -/
theorem wpiLandauerFloor_ratio_eq_inv_speedup {Hex₀ HexCat : Substrate}
    {N₀ Ncat c τ I : ℝ}
    (hMatch : HexCat.overhead = Hex₀.overhead)
    (hN₀ : 0 < N₀) (hNcat : 0 < Ncat) (hc : 0 < c) (hτ : 0 < τ) (hI : 0 < I) :
    wpiLandauerFloor HexCat Ncat c τ I / wpiLandauerFloor Hex₀ N₀ c τ I =
      1 / speedupFactor N₀ Ncat := by
  rw [wpiLandauerFloor_def, wpiLandauerFloor_def, speedupFactor_def, hMatch]
  have hF : Hex₀.overhead ≠ 0 := ne_of_gt Hex₀.overhead_pos
  have hN₀' : N₀ ≠ 0 := ne_of_gt hN₀
  have hNcat' : Ncat ≠ 0 := ne_of_gt hNcat
  have hc' : c ≠ 0 := ne_of_gt hc
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  have hI' : I ≠ 0 := ne_of_gt hI
  field_simp

end WattsPerIntelligence

/-! ### Section 2: Barrier Reduction & Catalyst Properties -/

section BarrierAndCatalyst

/-- **Definition 1**: for positive operation counts $N_0, N_1 > 0$, the
logarithmic operation barrier reduction equals $\log_2 \Gamma(\Task)$:
$$\Barrier(\Sys_0, \Task) - \Barrier(\Sys_1, \Task) = \log_2 \Gamma(\Task).$$ -/
theorem operationBarrier_sub_eq_logb_speedup {N₀ N₁ : ℝ} (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    operationBarrier N₀ - operationBarrier N₁ = Real.logb 2 (speedupFactor N₀ N₁) := by
  rw [operationBarrier_def, operationBarrier_def, speedupFactor_def,
    Real.logb_div (ne_of_gt hN₀) (ne_of_gt hN₁)]

/-- Under pathway opening (Condition 1 of Definition 2), on every finite
class task $\Task \subseteq \Class$, the speed-up exceeds $1$, the catalytic barrier is strictly
below the baseline barrier, and the barrier reduction $\log_2 \Gamma(\Task)$ is strictly positive.
-/
theorem HasPathwayOpening.operationBarrier_lt {α : Type*} {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {I N : CompSystem → Finset α → ℝ}
    (hPath : HasPathwayOpening C Sys₀ SysCat I N) {T : Finset α} (hT : IsClassTask C T) :
    1 < speedupFactor (N Sys₀ T) (N SysCat T) ∧
      operationBarrier (N SysCat T) < operationBarrier (N Sys₀ T) ∧
      0 < Real.logb 2 (speedupFactor (N Sys₀ T) (N SysCat T)) := by
  have hCatPos := hPath.nop_cat_pos T hT
  have hZeroPos := hPath.nop_zero_pos hT
  have hLt := hPath.nop_cat_lt_nop_zero T hT
  have hGamma : 1 < speedupFactor (N Sys₀ T) (N SysCat T) := one_lt_speedupFactor hCatPos hLt
  have hLogPos : 0 < Real.logb 2 (speedupFactor (N Sys₀ T) (N SysCat T)) :=
    Real.logb_pos (by norm_num) hGamma
  have hSub := operationBarrier_sub_eq_logb_speedup hZeroPos hCatPos
  exact ⟨hGamma, by linarith, hLogPos⟩

/-- Exact characterization of zero-reconfiguration ($\Delta_K^{\mathrm{cycle}} = 0$) in
Condition 2 of Definition 2: `HasBoundedReconfiguration SysCat Spost 0
Erestore c` holds if and only if the post-cycle state coincides bit-exactly with
$\idle(\Alg_{\mathrm{cat}})$ and $0 \le \Erestore$. In particular, the zero-reconfiguration
regime is non-vacuous. -/
theorem HasBoundedReconfiguration.zero_iff (SysCat : CompSystem) (Spost : List Bool)
    (Erestore c : ℝ) :
    HasBoundedReconfiguration SysCat Spost 0 Erestore c ↔
      Spost = SysCat.alg.idle ∧ 0 ≤ Erestore := by
  constructor
  · intro h
    have hDist : prefixInfoDist Spost SysCat.alg.idle = 0 := Nat.eq_zero_of_le_zero h.info_dist_le
    have hEq : Spost = SysCat.alg.idle := (prefixInfoDist_eq_zero_iff _ _).mp hDist
    have hE := h.restore_energy_ge
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hE
    exact ⟨hEq, hE⟩
  · rintro ⟨rfl, hE⟩
    refine ⟨?_, ?_⟩
    · rw [prefixInfoDist_self]
    · simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact hE

/-- Consequence of Equation (7) (`\label{eq:selectivity}`, `samplepaper.tex` lines 403–404):
under structural selectivity, the structural-information parameter $\eta$ cannot exceed the
algorithmic mutual information $\mu = \MutInfo(\descop(\Hw_{\mathrm{exec,cat}}) : \sigma(\Class))$.
-/
theorem HasStructuralSelectivity.eta_le_prefixMutualInfoReal {α : Type*} {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {N : CompSystem → Finset α → ℝ} {δ η : ℝ}
    (hSel : HasStructuralSelectivity C Sys₀ SysCat N δ η) :
    η ≤ prefixMutualInfoReal SysCat.execSubstrate.desc C.descriptor := by
  rw [prefixMutualInfoReal_def]
  have h := hSel.conditional_compression
  linarith

/-- Consequence of Equation (6): under structural selectivity with margin
$\delta > 0$, for every $a < 1 + \delta$, the speed-up $\Gamma(\Task')$ strictly exceeds $a$
eventually along `unboundedTasksFilter C`. -/
theorem HasStructuralSelectivity.eventually_speedup_gt {α : Type*} {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {N : CompSystem → Finset α → ℝ} {δ η : ℝ}
    (hSel : HasStructuralSelectivity C Sys₀ SysCat N δ η) {a : ℝ} (ha : a < 1 + δ) :
    ∀ᶠ T' in unboundedTasksFilter C, a < speedupFactor (N Sys₀ T') (N SysCat T') := by
  have hlt : (a : EReal) <
      Filter.liminf (fun T' : Finset α ↦ (speedupFactor (N Sys₀ T') (N SysCat T') : EReal))
        (unboundedTasksFilter C) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ha) hSel.transfer_liminf
  have hev := Filter.eventually_lt_of_lt_liminf hlt
  filter_upwards [hev] with T' hT'
  exact EReal.coe_lt_coe_iff.mp hT'

/-- Matched-overhead catalytic WPI floor ratio directly from `IsAlgorithmicCatalyst`
(`samplepaper.tex` lines 267–269). -/
theorem IsAlgorithmicCatalyst.wpiLandauerFloor_ratio {α : Type*} {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {I N : CompSystem → Finset α → ℝ}
    {Spost : List Bool} {deltaKCycle : ℕ} {Erestore c δ η τ : ℝ}
    (hCat : IsAlgorithmicCatalyst C Sys₀ SysCat I N Spost deltaKCycle Erestore c δ η)
    (hMatch : SysCat.execSubstrate.overhead = Sys₀.execSubstrate.overhead)
    {T : Finset α} (hT : IsClassTask C T)
    (hc : 0 < c) (hτ : 0 < τ) (hI : 0 < I Sys₀ T) :
    wpiLandauerFloor SysCat.execSubstrate (N SysCat T) c τ (I SysCat T) /
      wpiLandauerFloor Sys₀.execSubstrate (N Sys₀ T) c τ (I Sys₀ T) =
      1 / speedupFactor (N Sys₀ T) (N SysCat T) := by
  rw [hCat.pathwayOpening.matched_intelligence T hT]
  exact wpiLandauerFloor_ratio_eq_inv_speedup hMatch
    (hCat.pathwayOpening.nop_zero_pos hT) (hCat.pathwayOpening.nop_cat_pos T hT) hc hτ hI

end BarrierAndCatalyst

/-! ### Section 3: Substrate Refinement & Lemma 1 -/

section SubstrateMonotonicity

/-- Reflexivity of substrate refinement: every substrate refines itself with overhead
`prefixSelfConst`. -/
theorem refinesSubstrate_refl (H : Substrate) :
    RefinesSubstrate H H prefixSelfConst :=
  refinesSubstrate_iff.mpr (prefixComplexityCond_self_le H.desc)

/-- Transitivity of substrate refinement: if $\Hw_2$ refines $\Hw_1$ with overhead $c_1$ and
$\Hw_1$ refines $\Hw_0$ with overhead $c_2$, then $\Hw_2$ refines $\Hw_0$ with overhead
$c_2 + c_1 + c_{\mathrm{trans}}$. -/
theorem refinesSubstrate_trans {H₂ H₁ H₀ : Substrate} {c₁ c₂ : ℕ}
    (h21 : RefinesSubstrate H₂ H₁ c₁) (h10 : RefinesSubstrate H₁ H₀ c₂) :
    RefinesSubstrate H₂ H₀ (c₂ + c₁ + prefixTransConst) := by
  rw [refinesSubstrate_iff] at h21 h10 ⊢
  calc prefixComplexityCond H₀.desc H₂.desc
      ≤ prefixComplexityCond H₀.desc H₁.desc + prefixComplexityCond H₁.desc H₂.desc +
          prefixTransConst :=
        prefixComplexityCond_le_add_trans H₀.desc H₁.desc H₂.desc
    _ ≤ c₂ + c₁ + prefixTransConst := by omega

/-- Conditional prefix-complexity step in the proof of Lemma 1 (`\label{lem:monotone}`,
`samplepaper.tex` lines 300–306): if $\Hw'$ refines $\Hw$ with overhead $c_{\mathrm{ref}}$, then
for every string $x$,
$$K_U(x \mid \descop(\Hw')) \le
  K_U(x \mid \descop(\Hw)) + (c_{\mathrm{ref}} + c_{\mathrm{trans}}).$$ -/
theorem prefixComplexityCond_le_of_refinesSubstrate {H' H : Substrate} {cRef : ℕ}
    (hRef : RefinesSubstrate H' H cRef) (x : List Bool) :
    prefixComplexityCond x H'.desc ≤ prefixComplexityCond x H.desc + (cRef + prefixTransConst) := by
  rw [refinesSubstrate_iff] at hRef
  have hTrans := prefixComplexityCond_le_add_trans x H.desc H'.desc
  omega

/-- **Lemma 1 (`\label{lem:monotone}`, Substrate monotonicity — mutual information inequality)**:
if $\Hw'$ refines $\Hw$ with overhead $c_{\mathrm{ref}}$, then
$$\MutInfo(\descop(\Hw') : \sigma(\Class)) \ge
  \MutInfo(\descop(\Hw) : \sigma(\Class)) - (c_{\mathrm{ref}} + c_{\mathrm{trans}}).$$ -/
theorem substrate_monotonicity {α : Type*} (C : TaskClass α) {H' H : Substrate} {cRef : ℕ}
    (hRef : RefinesSubstrate H' H cRef) :
    prefixMutualInfoReal H.desc C.descriptor - ((cRef + prefixTransConst : ℕ) : ℝ) ≤
      prefixMutualInfoReal H'.desc C.descriptor := by
  rw [prefixMutualInfoReal_def, prefixMutualInfoReal_def]
  have hNat := prefixComplexityCond_le_of_refinesSubstrate hRef C.descriptor
  have hReal : (prefixComplexityCond C.descriptor H'.desc : ℝ) ≤
      (prefixComplexityCond C.descriptor H.desc : ℝ) + ((cRef + prefixTransConst : ℕ) : ℝ) := by
    exact_mod_cast hNat
  linarith

/-- **Lemma 1 (`\label{lem:monotone}`, Substrate monotonicity — $\eta$-inequality)**:
if $\Hw'$ refines $\Hw$ with overhead $c_{\mathrm{ref}}$ and $\Hw$ satisfies Equation (7) with
structural-information parameter $\eta$, then $\Hw'$ satisfies
Equation (7) with parameter $\eta - (c_{\mathrm{ref}} + c_{\mathrm{trans}})$ (and its maximal
structural-information parameter $\eta' = \MutInfo(\descop(\Hw') : \sigma(\Class))$ satisfies
$\eta' \ge \eta - (c_{\mathrm{ref}} + c_{\mathrm{trans}})$). -/
theorem substrate_monotonicity_eta {α : Type*} (C : TaskClass α) {H' H : Substrate} {cRef : ℕ}
    {η : ℝ} (hRef : RefinesSubstrate H' H cRef)
    (hSel : (prefixComplexityCond C.descriptor H.desc : ℝ) ≤
      (prefixComplexity C.descriptor : ℝ) - η) :
    (prefixComplexityCond C.descriptor H'.desc : ℝ) ≤
      (prefixComplexity C.descriptor : ℝ) - (η - ((cRef + prefixTransConst : ℕ) : ℝ)) ∧
    η - ((cRef + prefixTransConst : ℕ) : ℝ) ≤ prefixMutualInfoReal H'.desc C.descriptor := by
  have hMono := substrate_monotonicity C hRef
  rw [prefixMutualInfoReal_def, prefixMutualInfoReal_def] at hMono
  constructor
  · linarith
  · rw [prefixMutualInfoReal_def]
    linarith

end SubstrateMonotonicity

end Papers.arxiv_2604_20897

end
