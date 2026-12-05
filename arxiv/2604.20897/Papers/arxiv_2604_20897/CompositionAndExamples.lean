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

public import Papers.arxiv_2604_20897.SelectivityAndCoupling
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Catalyst Composition, Affine-SAT Example, and Catalytic-Computation Limit (`arXiv:2604.20897v2`)

This module formalizes Sections 6 and 7 of Elija Perrier, *"Watts-per-Intelligence Part II:
Algorithmic Catalysis"* (`arXiv:2604.20897v2`):

- **Section 6 — Theorem 4**:
  multiplicativity of speed-up $\Gamma_{1\circ 2} \ge \Gamma_1 \cdot \Gamma_2$, max-refinement
  structural information bound $\eta_{1\circ 2} \ge \max\{\eta_1, \eta_2\} - c_U$, repaired
  additive bound under conditional information gain, closure of `IsAlgorithmicCatalyst` under
  composition of a refined chain $\Sys_0 \to \Sys_1 \to \Sys_2$, and composite adaptation-energy
  lower bound wired directly from Theorem 2 (`ReversibleAdaptationSim`).
- **Section 7.1 — Affine-SAT worked example**:
  genuine `AffineSubspace (ZMod 2) (Fin n → ZMod 2)` and `Computability.CNFFormula`
  task class $\Class_{n, V}$ (proved infinite for $n > 0$), exact payload length $nd + n$,
  prefix-complexity upper bounds on both the raw payload and the self-delimiting descriptor
  $\sigma(\Class_{n, d})$, subspace cardinality $2^d$, speed-up $\Gamma = 2^{n-d}$,
  selectivity slack for $d \ge 1$, affine-independence uniqueness, unconditional non-degenerate
  `IsAlgorithmicCatalyst` witness, and Equation (20) wired directly
  from Theorem 2.
- **Section 7.2 — Proposition 1**:
  non-vacuous exact restoration at $\Delta_K^{\mathrm{cycle}} = 0$, $O(1)$ selectivity bound for
  constant-length descriptors via Theorem 1, and non-tautological collapse of Theorem 3's
  coupling bracket to $0 \le \Eadapt$ and $0 \le N_{\mathrm{inf}}^*$.

## Main declarations

- `Papers.arxiv_2604_20897.composition_speedup_eq_mul`,
  `Papers.arxiv_2604_20897.composition_speedup_ge`,
  `Papers.arxiv_2604_20897.composition_eta_ge_max`,
  `Papers.arxiv_2604_20897.composition_eta_ge_add_of_condGain`,
  `Papers.arxiv_2604_20897.composition_isAlgorithmicCatalyst`,
  `Papers.arxiv_2604_20897.composition_adaptationEnergy_ge`: Theorem 4.
- `Papers.arxiv_2604_20897.finAssignToNat`,
  `Papers.arxiv_2604_20897.IsThreeSATOn`,
  `Papers.arxiv_2604_20897.threeSATSolutions`,
  `Papers.arxiv_2604_20897.MatchesAffineSubspace`,
  `Papers.arxiv_2604_20897.encodeAffineBasis`,
  `Papers.arxiv_2604_20897.length_rawAffineBasis`,
  `Papers.arxiv_2604_20897.prefixComplexity_rawAffineBasis_le`,
  `Papers.arxiv_2604_20897.exists_selfDelim_prefixComplexity_le`,
  `Papers.arxiv_2604_20897.prefixAffineEncConst`,
  `Papers.arxiv_2604_20897.prefixComplexity_encodeAffineBasis_le`,
  `Papers.arxiv_2604_20897.affineSATTaskClass`,
  `Papers.arxiv_2604_20897.affineSATTaskClass_infinite`,
  `Papers.arxiv_2604_20897.card_affineSubspace`,
  `Papers.arxiv_2604_20897.affineSATSpeedup_eq_two_pow`,
  `Papers.arxiv_2604_20897.affineSAT_selectivity_slack`,
  `Papers.arxiv_2604_20897.affineSAT_isAlgorithmicCatalyst`,
  `Papers.arxiv_2604_20897.affineSAT_exists_nondegenerate_catalyst`,
  `Papers.arxiv_2604_20897.affineSAT_unique_of_affineIndependent`,
  `Papers.arxiv_2604_20897.affineSAT_adaptationEnergy_ge`: Section 7.1.
- `Papers.arxiv_2604_20897.ccLimit_exact_restoration`,
  `Papers.arxiv_2604_20897.ccLimit_selectivity_bound`,
  `Papers.arxiv_2604_20897.ccLimit_coupling_degenerates`: Proposition 1.
-/

public section

namespace Papers.arxiv_2604_20897

open Computability Filter
open scoped KolmogorovComplexity

/-! ### Section 1: Theorem 4 — Composition of Catalysts -/

section CompositionOfCatalysts

/-- Multiplicative identity for composed speed-ups along a chain $\Sys_0 \to \Sys_1 \to \Sys_2$
(`samplepaper.tex` lines 697–702). -/
theorem composition_speedup_eq_mul {N₀ N₁ N₂ : ℝ} (hN₁ : N₁ ≠ 0) :
    speedupFactor N₀ N₂ = speedupFactor N₀ N₁ * speedupFactor N₁ N₂ := by
  rw [speedupFactor_def, speedupFactor_def, speedupFactor_def]
  field_simp

/-- **Theorem 4 (`\label{thm:composition}`, Part 1 — Multiplicativity of speed-up, Equation (17)
`\label{eq:composition}`)**: along a catalyst chain $\Sys_0 \to \Sys_1 \to \Sys_2$, if
$\Gamma_1 \le \Gamma_{0\to 1}$ and $\Gamma_2 \le \Gamma_{1\to 2}$ with $\Gamma_1, \Gamma_2 \ge 0$,
then $\Gamma_{1\circ 2} = \Gamma_{0\to 2} \ge \Gamma_1 \cdot \Gamma_2$. -/
theorem composition_speedup_ge {N₀ N₁ N₂ Γ₁ Γ₂ : ℝ}
    (hN₁ : 0 < N₁) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂)
    (h₁ : Γ₁ ≤ speedupFactor N₀ N₁) (h₂ : Γ₂ ≤ speedupFactor N₁ N₂) :
    Γ₁ * Γ₂ ≤ speedupFactor N₀ N₂ := by
  rw [composition_speedup_eq_mul (N₁ := N₁) (ne_of_gt hN₁)]
  exact mul_le_mul h₁ h₂ hΓ₂ (hΓ₁.trans h₁)

/-- **Theorem 4 (`\label{thm:composition}`, Part 2 — Max-refinement structural information bound,
Equation (17) `\label{eq:composition}`)**: if $\Hw_2$ refines $\Hw_1$ with overhead
$c_{\mathrm{ref}}$ and $\Hw_1, \Hw_2$ satisfy Equation (7) with parameters $\eta_1, \eta_2$, then
$$\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \ge
  \max\{\eta_1, \eta_2\} - (c_{\mathrm{ref}} + c_{\mathrm{trans}}).$$ -/
theorem composition_eta_ge_max {α : Type*} (C : TaskClass α)
    {H₁ H₂ : Substrate} {cRef : ℕ} {η₁ η₂ : ℝ}
    (hRef : RefinesSubstrate H₂ H₁ cRef)
    (hEta₁ : (prefixComplexityCond C.descriptor H₁.desc : ℝ) ≤
      (prefixComplexity C.descriptor : ℝ) - η₁)
    (hEta₂ : (prefixComplexityCond C.descriptor H₂.desc : ℝ) ≤
      (prefixComplexity C.descriptor : ℝ) - η₂) :
    max η₁ η₂ - ((cRef + prefixTransConst : ℕ) : ℝ) ≤
      prefixMutualInfoReal H₂.desc C.descriptor := by
  have h1 := (substrate_monotonicity_eta C hRef hEta₁).2
  have h2 : η₂ - ((cRef + prefixTransConst : ℕ) : ℝ) ≤
      prefixMutualInfoReal H₂.desc C.descriptor := by
    rw [prefixMutualInfoReal_def]
    have hNonneg : (0 : ℝ) ≤ ((cRef + prefixTransConst : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [sub_le_iff_le_add, max_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 4 (`\label{thm:composition}`, Part 2b — Repaired additive bound under conditional
information gain)**: if stage 1 encodes $\eta_1 - c_1$ bits about $\sigma(\Class)$ and stage 2
contributes $\eta_2 - c_2$ additional bits conditioned on stage 1
($K_U(\sigma \mid \descop(\Hw_1)) - K_U(\sigma \mid \descop(\Hw_2)) \ge \eta_2 - c_2$), then
$$\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \ge \eta_1 + \eta_2 - (c_1 + c_2).$$ -/
theorem composition_eta_ge_add_of_condGain {α : Type*} (C : TaskClass α)
    (H₁ H₂ : Substrate) {η₁ η₂ c₁ c₂ : ℝ}
    (hStage₁ : η₁ - c₁ ≤ prefixMutualInfoReal H₁.desc C.descriptor)
    (hGain₂ : η₂ - c₂ ≤
      (prefixComplexityCond C.descriptor H₁.desc : ℝ) -
        (prefixComplexityCond C.descriptor H₂.desc : ℝ)) :
    η₁ + η₂ - (c₁ + c₂) ≤ prefixMutualInfoReal H₂.desc C.descriptor := by
  rw [prefixMutualInfoReal_telescope H₁.desc H₂.desc C.descriptor]
  linarith

/-- **Theorem 4 (`\label{thm:composition}`, Closure of `IsAlgorithmicCatalyst` under
composition)**: if $\Sys_0 \to \Sys_1 \to \Sys_2$ is a chain of algorithmic catalysts on a common
task class $\Class$ and $\Hw_{\mathrm{exec},2}$ refines $\Hw_{\mathrm{exec},1}$ with overhead
$c_{\mathrm{ref}}$, then $\Sys_2$ is an algorithmic catalyst for $\Sys_0$ on $\Class$ with
multiplicative asymptotic transfer margin $(1 + \delta_1)(1 + \delta_2) - 1 > 0$ and structural
information parameter $\max\{\eta_1 - (c_{\mathrm{ref}} + c_{\mathrm{trans}}), \eta_2\} > 0$. -/
theorem composition_isAlgorithmicCatalyst {α : Type*} {C : TaskClass α}
    {Sys₀ Sys₁ Sys₂ : CompSystem} {I N : CompSystem → Finset α → ℝ}
    {Spost₁ Spost₂ : List Bool} {dK₁ dK₂ : ℕ} {Eres₁ Eres₂ c δ₁ δ₂ η₁ η₂ : ℝ} {cRef : ℕ}
    (hCat₁ : IsAlgorithmicCatalyst C Sys₀ Sys₁ I N Spost₁ dK₁ Eres₁ c δ₁ η₁)
    (hCat₂ : IsAlgorithmicCatalyst C Sys₁ Sys₂ I N Spost₂ dK₂ Eres₂ c δ₂ η₂)
    (hRef : RefinesSubstrate Sys₂.execSubstrate Sys₁.execSubstrate cRef) :
    IsAlgorithmicCatalyst C Sys₀ Sys₂ I N Spost₂ dK₂ Eres₂ c
      ((1 + δ₁) * (1 + δ₂) - 1)
      (max (η₁ - ((cRef + prefixTransConst : ℕ) : ℝ)) η₂) := by
  refine ⟨?_, hCat₂.boundedReconfiguration, ?_⟩
  · refine ⟨fun T hT ↦ (hCat₂.pathwayOpening.matched_intelligence T hT).trans
      (hCat₁.pathwayOpening.matched_intelligence T hT),
      hCat₂.pathwayOpening.nop_cat_pos,
      fun T hT ↦ lt_trans (hCat₂.pathwayOpening.nop_cat_lt_nop_zero T hT)
        (hCat₁.pathwayOpening.nop_cat_lt_nop_zero T hT)⟩
  · have hδ₁ := hCat₁.structuralSelectivity.delta_pos
    have hδ₂ := hCat₂.structuralSelectivity.delta_pos
    have hδPos : 0 < (1 + δ₁) * (1 + δ₂) - 1 := by nlinarith
    have hηPos : 0 < max (η₁ - ((cRef + prefixTransConst : ℕ) : ℝ)) η₂ :=
      lt_of_lt_of_le hCat₂.structuralSelectivity.eta_pos (le_max_right _ _)
    refine ⟨hCat₁.structuralSelectivity.infinite_class, hδPos, hηPos, ?_, ?_⟩
    · have hLimEq : (1 + ((1 + δ₁) * (1 + δ₂) - 1) : ℝ) = (1 + δ₁) * (1 + δ₂) := by ring
      rw [hLimEq]
      have : (unboundedTasksFilter C).NeBot :=
        unboundedTasksFilter_neBot hCat₁.structuralSelectivity.infinite_class
      refine le_of_forall_lt fun b hb ↦ ?_
      cases b with
      | bot =>
        have hEv : ∀ᶠ T' in unboundedTasksFilter C,
            (⊥ : EReal) < (speedupFactor (N Sys₀ T') (N Sys₂ T') : EReal) :=
          Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (by
          refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [eventually_isClassTask_unboundedTasksFilter C] with T' hT'
          exact EReal.coe_le_coe_iff.mpr (le_of_lt (speedupFactor_pos
            (hCat₁.pathwayOpening.nop_zero_pos hT') (hCat₂.pathwayOpening.nop_cat_pos T' hT'))))
      | top => exact absurd hb (not_lt_of_ge le_top)
      | coe r =>
        have hrLt : r < (1 + δ₁) * (1 + δ₂) := EReal.coe_lt_coe_iff.mp hb
        let p : ℝ := (1 + δ₁) * (1 + δ₂)
        let θ : ℝ := min ((p - r) / (2 * ((1 + δ₁) + (1 + δ₂))))
          (min (1 + δ₁) (1 + δ₂) / 2)
        have hSumPos : 0 < (1 + δ₁) + (1 + δ₂) := by linarith
        have hθPos : 0 < θ := lt_min (div_pos (by linarith) (by linarith))
          (half_pos (lt_min (by linarith) (by linarith)))
        let a₁ : ℝ := (1 + δ₁) - θ
        let a₂ : ℝ := (1 + δ₂) - θ
        have ha₁Pos : 0 < a₁ := by
          have h1 : θ ≤ (1 + δ₁) / 2 := le_trans (min_le_right _ _)
            (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          dsimp [a₁]; linarith
        have ha₂Pos : 0 < a₂ := by
          have h2 : θ ≤ (1 + δ₂) / 2 := le_trans (min_le_right _ _)
            (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          dsimp [a₂]; linarith
        have ha₁Lt : a₁ < 1 + δ₁ := by dsimp [a₁]; linarith
        have ha₂Lt : a₂ < 1 + δ₂ := by dsimp [a₂]; linarith
        have hProdGt : r < a₁ * a₂ := by
          have hθLe : θ ≤ (p - r) / (2 * ((1 + δ₁) + (1 + δ₂))) := min_le_left _ _
          have hMul : θ * (2 * ((1 + δ₁) + (1 + δ₂))) ≤ p - r :=
            (le_div_iff₀ (by linarith)).mp hθLe
          have hSq : 0 ≤ θ * θ := mul_self_nonneg θ
          dsimp [a₁, a₂, p] at hMul ⊢
          nlinarith
        have hEv₁ := hCat₁.structuralSelectivity.eventually_speedup_gt ha₁Lt
        have hEv₂ := hCat₂.structuralSelectivity.eventually_speedup_gt ha₂Lt
        have hEvProd : ∀ᶠ T' in unboundedTasksFilter C,
            ((a₁ * a₂ : ℝ) : EReal) ≤ (speedupFactor (N Sys₀ T') (N Sys₂ T') : EReal) := by
          filter_upwards [hEv₁, hEv₂, eventually_isClassTask_unboundedTasksFilter C] with
            T' h1 h2 hT'
          have hN₁Pos := hCat₁.pathwayOpening.nop_cat_pos T' hT'
          exact EReal.coe_le_coe_iff.mpr (composition_speedup_ge hN₁Pos
            (le_of_lt ha₁Pos) (le_of_lt ha₂Pos) (le_of_lt h1) (le_of_lt h2))
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hProdGt)
          (Filter.le_liminf_of_le (by isBoundedDefault) hEvProd)
    · have hMono := (substrate_monotonicity_eta C hRef
        hCat₁.structuralSelectivity.conditional_compression).1
      have hComp₂ := hCat₂.structuralSelectivity.conditional_compression
      have hMax : max (η₁ - ((cRef + prefixTransConst : ℕ) : ℝ)) η₂ ≤
          (prefixComplexity C.descriptor : ℝ) -
            (prefixComplexityCond C.descriptor Sys₂.execSubstrate.desc : ℝ) :=
        max_le (by linarith) (by linarith)
      linarith

/-- **Theorem 4 (`\label{thm:composition}`, Part 3 — Composite adaptation-energy lower bound)**:
wired directly from Theorem 2 (`adaptationEnergy_ge_of_reversibleSim`) applied to the composite
adaptation substrate $\Hw_{\mathrm{adapt},2}$ with concatenated adaptation input
$\mathcal{D}_{\mathrm{tot}} = \langle \mathcal{D}_1, \mathcal{D}_2 \rangle$ and composite
structural information $\eta_{1\circ 2} \le \MutInfo(\descop(\Hw_{\mathrm{exec},2}) :
\sigma(\Class))$:
$$\Eadapt^{1\circ 2} \ge \Fover(\Hw_{\mathrm{adapt},2}) \, \Erasure \,
  \bigl[\eta_{1\circ 2} - \MutInfo(\mathcal{D}_{\mathrm{tot}} : \sigma(\Class)) - c_U\bigr]_+.$$
-/
theorem composition_adaptationEnergy_ge {α : Type*} (C : TaskClass α)
    (Sys₂ : CompSystem) (sim : ReversibleAdaptationSim)
    {S₀ D₁ D₂ adv : List Bool} {c₀ : ℕ} {Eadapt₁₂ Herase₁₂ c η₁₂ : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase₁₂)
    (hS₂ : sim.simFn S₀ (pairStrings D₁ D₂) adv = Sys₂.execSubstrate.desc)
    (hCondUninf : prefixComplexityCond C.descriptor (pairStrings D₁ D₂) ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ (pairStrings D₁ D₂)) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ (pairStrings D₁ D₂)) : ℝ) ≤ Herase₁₂)
    (hEta : η₁₂ ≤ prefixMutualInfoReal Sys₂.execSubstrate.desc C.descriptor)
    (hFloor : energyFloor Sys₂.adaptSubstrate Herase₁₂ c ≤ Eadapt₁₂) :
    Sys₂.adaptSubstrate.overhead * c *
      posPart (η₁₂ - prefixMutualInfoReal (pairStrings D₁ D₂) C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) ≤ Eadapt₁₂ := by
  have hThm2 := adaptationEnergy_ge_of_reversibleSim C Sys₂.adaptSubstrate sim hc hHerase
    hS₂ hCondUninf hAdv hFloor
  have hMono : posPart (η₁₂ - prefixMutualInfoReal (pairStrings D₁ D₂) C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) ≤
      posPart (prefixMutualInfoReal Sys₂.execSubstrate.desc C.descriptor -
        prefixMutualInfoReal (pairStrings D₁ D₂) C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) :=
    posPart_mono (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_left hMono
    (mul_nonneg Sys₂.adaptSubstrate.overhead_nonneg hc)) hThm2

end CompositionOfCatalysts

/-! ### Section 2: Worked Affine-SAT Example -/

section AffineSATExample

/-- Canonical isomorphism between `Bool` and `ZMod 2`: `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Inverse isomorphism from `ZMod 2` to `Bool`: `0 ↦ false`, `1 ↦ true`. -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Definitional expansion of `boolToZMod2`. -/
lemma boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := by
  rfl

/-- Definitional expansion of `zmod2ToBool`. -/
lemma zmod2ToBool_def (x : ZMod 2) : zmod2ToBool x = decide (x = 1) := by
  rfl

@[simp, grind =]
lemma zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  rw [zmod2ToBool_def, boolToZMod2_def]
  cases b <;> rfl

@[simp, grind =]
lemma boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  rw [boolToZMod2_def, zmod2ToBool_def]
  fin_cases x <;> rfl

/-- Pointwise conversion from Boolean assignments `Fin n → Bool` to `Fin n → ZMod 2`. -/
def assignToVec {n : ℕ} (τ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ boolToZMod2 (τ i)

/-- Pointwise conversion from `Fin n → ZMod 2` to Boolean assignments `Fin n → Bool`. -/
def vecToAssign {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i ↦ zmod2ToBool (v i)

/-- Definitional expansion of `assignToVec`. -/
lemma assignToVec_apply {n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    assignToVec τ i = boolToZMod2 (τ i) := by
  rfl

/-- Definitional expansion of `vecToAssign`. -/
lemma vecToAssign_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    vecToAssign v i = zmod2ToBool (v i) := by
  rfl

@[simp, grind =]
lemma vecToAssign_assignToVec {n : ℕ} (τ : Fin n → Bool) : vecToAssign (assignToVec τ) = τ := by
  ext i
  rw [vecToAssign_apply, assignToVec_apply, zmod2ToBool_boolToZMod2]

@[simp, grind =]
lemma assignToVec_vecToAssign {n : ℕ} (v : Fin n → ZMod 2) : assignToVec (vecToAssign v) = v := by
  ext i
  rw [assignToVec_apply, vecToAssign_apply, boolToZMod2_zmod2ToBool]

/-- Canonical extension of a finite Boolean assignment `τ : Fin n → Bool` to `ℕ → Bool`, padding
indices `i ≥ n` with `false`. -/
def finAssignToNat {n : ℕ} (τ : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then τ ⟨i, h⟩ else false

/-- Definitional expansion of `finAssignToNat`. -/
lemma finAssignToNat_def {n : ℕ} (τ : Fin n → Bool) (i : ℕ) :
    finAssignToNat τ i = if h : i < n then τ ⟨i, h⟩ else false := by
  rfl

/-- Evaluation of `finAssignToNat τ` at an index `i < n`. -/
@[simp]
lemma finAssignToNat_lt {n : ℕ} (τ : Fin n → Bool) {i : ℕ} (hi : i < n) :
    finAssignToNat τ i = τ ⟨i, hi⟩ := by
  rw [finAssignToNat_def]
  split_ifs
  rfl

/-- Predicate asserting that `Φ : CNFFormula` is a $3$-CNF formula on `n` variables
`0, ..., n - 1`: every clause has length `3` and every literal variable index is `< n`. -/
def IsThreeSATOn (n : ℕ) (Φ : CNFFormula) : Prop :=
  ∀ c ∈ Φ, c.length = 3 ∧ ∀ lit ∈ c, lit.1 < n

/-- Definitional expansion of `IsThreeSATOn`. -/
lemma isThreeSATOn_def (n : ℕ) (Φ : CNFFormula) :
    IsThreeSATOn n Φ = (∀ c ∈ Φ, c.length = 3 ∧ ∀ lit ∈ c, lit.1 < n) := by
  rfl

/-- Logical characterization of `IsThreeSATOn`. -/
@[simp, grind =]
lemma isThreeSATOn_iff {n : ℕ} {Φ : CNFFormula} :
    IsThreeSATOn n Φ ↔ ∀ c ∈ Φ, c.length = 3 ∧ ∀ lit ∈ c, lit.1 < n := by
  rfl

/-- The set of satisfying Boolean assignments `Fin n → Bool` of a $3$-CNF formula `Φ` on `n`
variables. -/
def threeSATSolutions (n : ℕ) (Φ : CNFFormula) : Set (Fin n → Bool) :=
  {τ | IsThreeSATOn n Φ ∧ CNFFormula.Satisfies (finAssignToNat τ) Φ}

/-- Definitional expansion of `threeSATSolutions`. -/
lemma threeSATSolutions_def (n : ℕ) (Φ : CNFFormula) :
    threeSATSolutions n Φ =
      {τ | IsThreeSATOn n Φ ∧ CNFFormula.Satisfies (finAssignToNat τ) Φ} := by
  rfl

/-- A `CNFFormula` `Φ` belongs to the affine-SAT class $\Class_{n, V}$
(`samplepaper.tex` lines 740–745) when `Φ` is a $3$-CNF formula on `n` variables whose satisfying
Boolean assignments coincide with the Boolean lift of the `ZMod 2`-affine subspace $V$. -/
def MatchesAffineSubspace {n : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (Φ : CNFFormula) : Prop :=
  IsThreeSATOn n Φ ∧
    ∀ τ : Fin n → Bool, CNFFormula.Satisfies (finAssignToNat τ) Φ ↔ assignToVec τ ∈ V

/-- Logical characterization of `MatchesAffineSubspace`. -/
@[simp, grind =]
lemma matchesAffineSubspace_iff {n : ℕ} {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    {Φ : CNFFormula} :
    MatchesAffineSubspace V Φ ↔
      IsThreeSATOn n Φ ∧
        ∀ τ : Fin n → Bool, CNFFormula.Satisfies (finAssignToNat τ) Φ ↔ assignToVec τ ∈ V := by
  rfl

/-- Canonical binary encoding of a $d$-dimensional affine subspace
$V = x_0 + \mathrm{span}(b_1, \dots, b_d) \subseteq (\mathrm{ZMod}\ 2)^n$ as its offset vector in
$\{0,1\}^n$ concatenated with $d$ basis vectors in $\{0,1\}^n$, wrapped with `selfDelim` for
self-delimiting descriptor encoding on $U$ (`samplepaper.tex` lines 746–755). -/
def encodeAffineBasis (n d : ℕ) (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool) :
    List Bool :=
  selfDelim (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j))

/-- Definitional expansion of `encodeAffineBasis`. -/
lemma encodeAffineBasis_def (n d : ℕ) (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool) :
    encodeAffineBasis n d offset basis =
      selfDelim (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j)) := by
  rfl

/-- Exact bit-length of the raw offset-and-basis payload `(offset, basis)` before self-delimiting
framing: $nd + n$ bits (`samplepaper.tex` line 753). -/
theorem length_rawAffineBasis (n d : ℕ) (offset : Fin n → Bool)
    (basis : Fin d → Fin n → Bool) :
    (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j)).length =
      n * d + n := by
  have h1 : (List.ofFn offset).length = n := List.length_ofFn
  have h2 : ((List.finRange d).flatMap fun j ↦ List.ofFn (basis j)).length = d * n := by
    induction d with
    | zero => simp
    | succ d ih =>
      simp only [List.finRange_succ, List.flatMap_cons, List.length_append, List.length_ofFn,
        List.flatMap_map]
      rw [ih (fun j ↦ basis j.succ)]
      ring
  rw [List.length_append, h1, h2]
  ring

/-- Prefix-complexity upper bound $K_U(\text{raw payload}) \le (nd + n) + 2\log_2(nd + n) + c$
for the offset-and-basis representation (`samplepaper.tex` line 753). -/
theorem prefixComplexity_rawAffineBasis_le (n d : ℕ) (offset : Fin n → Bool)
    (basis : Fin d → Fin n → Bool) :
    prefixComplexity
        (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j)) ≤
      n * d + n + 2 * Nat.log2 (n * d + n) + prefixLogConst := by
  have h := prefixComplexity_le_length_add_two_log_const
    (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j))
  rwa [length_rawAffineBasis] at h

/-- Uniform additive overhead for self-delimiting prefix wrapping `selfDelim`: there exists a
constant `c : ℕ` independent of `x` such that $K_U(\mathrm{selfDelim}(x)) \le K_U(x) + c$. -/
theorem exists_selfDelim_prefixComplexity_le :
    ∃ c : ℕ, ∀ x : List Bool, prefixComplexity (selfDelim x) ≤ prefixComplexity x + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_map₂_le
    (f := fun p : List Bool × List Bool ↦ selfDelim p.1)
    (primrec_selfDelim.comp Primrec.fst)
  exact ⟨prefixComplexity [] + c, fun x ↦ by have h := hc x []; dsimp at h; omega⟩

/-- Chosen universal additive constant combining the `selfDelim` wrapping overhead from
`exists_selfDelim_prefixComplexity_le` with `prefixLogConst`. -/
noncomputable def prefixAffineEncConst : ℕ :=
  Classical.choose exists_selfDelim_prefixComplexity_le + prefixLogConst

/-- Definitional expansion of `prefixAffineEncConst`. -/
lemma prefixAffineEncConst_def :
    prefixAffineEncConst =
      Classical.choose exists_selfDelim_prefixComplexity_le + prefixLogConst := by
  rfl

/-- Prefix-complexity upper bound
$K_U(\sigma(\Class_{n,d})) \le nd + n + 2\lfloor \log_2(nd + n) \rfloor + c_{\mathrm{enc}}$
for the self-delimiting affine-SAT class descriptor `encodeAffineBasis n d offset basis`
(`samplepaper.tex` line 753). -/
theorem prefixComplexity_encodeAffineBasis_le (n d : ℕ) (offset : Fin n → Bool)
    (basis : Fin d → Fin n → Bool) :
    prefixComplexity (encodeAffineBasis n d offset basis) ≤
      n * d + n + 2 * Nat.log2 (n * d + n) + prefixAffineEncConst := by
  have hWrap := Classical.choose_spec exists_selfDelim_prefixComplexity_le
    (List.ofFn offset ++ (List.finRange d).flatMap fun j ↦ List.ofFn (basis j))
  have hRaw := prefixComplexity_rawAffineBasis_le n d offset basis
  rw [encodeAffineBasis_def, prefixAffineEncConst_def]
  omega

/-- Canonical `TaskClass CNFFormula` associated to an affine subspace
$V \subseteq (\mathrm{ZMod}\ 2)^n$ generated by `offset` and `basis` of dimension $d$. -/
def affineSATTaskClass {n d : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool) :
    TaskClass CNFFormula where
  instances := {Φ | MatchesAffineSubspace V Φ}
  descriptor := encodeAffineBasis n d offset basis

/-- Instances field of `affineSATTaskClass`. -/
@[simp]
lemma affineSATTaskClass_instances {n d : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool) :
    (affineSATTaskClass V offset basis).instances = {Φ | MatchesAffineSubspace V Φ} := by
  rfl

/-- Descriptor field of `affineSATTaskClass`. -/
@[simp]
lemma affineSATTaskClass_descriptor {n d : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool) :
    (affineSATTaskClass V offset basis).descriptor = encodeAffineBasis n d offset basis := by
  rfl

/-- Whenever $n > 0$ and there is at least one $3$-SAT formula matching $V$, the affine-SAT
task class $\Class_{n, V}$ contains infinitely many distinct $3$-SAT formulas (obtained by
appending $k$ copies of a tautological clause $(x_0 \lor \neg x_0 \lor \neg x_0)$). -/
theorem affineSATTaskClass_infinite {n d : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool)
    (hn : 0 < n) {Φ : CNFFormula}
    (hΦ : MatchesAffineSubspace V Φ) :
    (affineSATTaskClass V offset basis).instances.Infinite := by
  rcases hΦ with ⟨hThree, hIff⟩
  let taut : Clause := [(0, true), (0, false), (0, false)]
  let f : ℕ → CNFFormula := fun k ↦ Φ ++ List.replicate k taut
  have hfInj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hLen := congrArg List.length hEq
    simp only [f, List.length_append, List.length_replicate] at hLen
    omega
  have hfMem : ∀ k : ℕ, f k ∈ (affineSATTaskClass V offset basis).instances := by
    intro k
    refine ⟨fun c hc ↦ ?_, fun τ ↦ ?_⟩
    · rcases List.mem_append.mp hc with hc₁ | hc₂
      · exact hThree c hc₁
      · have hEqTaut : c = taut := (List.mem_replicate.mp hc₂).2
        subst hEqTaut
        refine ⟨rfl, fun lit hlit ↦ ?_⟩
        simp only [taut, List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl <;> exact hn
    · rw [← hIff τ, CNFFormula.satisfies_iff, CNFFormula.satisfies_iff]
      constructor
      · intro hAll c hc
        exact hAll c (List.mem_append_left _ hc)
      · intro hAll c hc
        rcases List.mem_append.mp hc with hc₁ | hc₂
        · exact hAll c hc₁
        · have hEqTaut : c = taut := (List.mem_replicate.mp hc₂).2
          subst hEqTaut
          rw [Clause.satisfies_iff]
          cases hτ : finAssignToNat τ 0
          · exact ⟨(0, false), by simp [taut], by simp [hτ]⟩
          · exact ⟨(0, true), by simp [taut], by simp [hτ]⟩
  exact Set.infinite_of_injective_forall_mem hfInj hfMem

/-- Cardinality of a $d$-dimensional affine subspace $V \subseteq (\mathrm{ZMod}\ 2)^n$ is
exactly $2^d$ (`samplepaper.tex` line 765). -/
theorem card_affineSubspace {n : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    [Nonempty V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V.direction := by
  classical
  let p : V := Classical.arbitrary V
  have hEquiv : V ≃ V.direction :=
    { toFun := fun x ↦ ⟨x.1 - p.1, AffineSubspace.vsub_mem_direction x.2 p.2⟩
      invFun := fun v ↦ ⟨v.1 +ᵥ p.1, AffineSubspace.vadd_mem_of_mem_direction v.2 p.2⟩
      left_inv := fun x ↦ Subtype.ext (vsub_vadd x.1 p.1)
      right_inv := fun v ↦ Subtype.ext (vadd_vsub v.1 p.1) }
  rw [Fintype.card_congr hEquiv, Module.card_eq_pow_finrank (K := ZMod 2) (V := V.direction),
    ZMod.card 2]

/-- Exhaustive reference solver operation count $\Nop_0(n, k) := k \cdot 2^n \cdot n$ on a task
containing $k$ instances of $n$-variable affine-SAT formulas (`samplepaper.tex` line 759). -/
def affineSATBaselineNop (n k : ℕ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ n * (n : ℝ)

/-- Definitional expansion of `affineSATBaselineNop`. -/
lemma affineSATBaselineNop_def (n k : ℕ) :
    affineSATBaselineNop n k = (k : ℝ) * (2 : ℝ) ^ n * (n : ℝ) := by
  rfl

/-- Catalytic solver operation count $\Nop_{\mathrm{cat}}(d, n, k) := k \cdot 2^d \cdot n$ on
$k$ instances of $n$-variable affine-SAT formulas with solution subspace dimension $d$
(`samplepaper.tex` line 766). -/
def affineSATCatalystNop (d n k : ℕ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ d * (n : ℝ)

/-- Definitional expansion of `affineSATCatalystNop`. -/
lemma affineSATCatalystNop_def (d n k : ℕ) :
    affineSATCatalystNop d n k = (k : ℝ) * (2 : ℝ) ^ d * (n : ℝ) := by
  rfl

/-- Exact speed-up $\Gamma = 2^{n - d}$ of the affine-SAT catalytic solver for $d \le n$,
$n > 0$, $k > 0$ (`samplepaper.tex` lines 767–770). -/
theorem affineSATSpeedup_eq_two_pow {n d k : ℕ} (hd : d ≤ n) (hn : 0 < n) (hk : 0 < k) :
    speedupFactor (affineSATBaselineNop n k) (affineSATCatalystNop d n k) =
      (2 : ℝ) ^ (n - d) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  rw [speedupFactor_def, affineSATBaselineNop_def, affineSATCatalystNop_def]
  have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit]
  field_simp

/-- Exact logarithmic speed-up $\log_2 \Gamma = n - d$ for the affine-SAT catalyst
(`samplepaper.tex` line 769). -/
theorem logb_affineSATSpeedup_eq {n d k : ℕ} (hd : d ≤ n) (hn : 0 < n) (hk : 0 < k) :
    Real.logb 2 (speedupFactor (affineSATBaselineNop n k) (affineSATCatalystNop d n k)) =
      ((n - d : ℕ) : ℝ) := by
  rw [affineSATSpeedup_eq_two_pow hd hn hk, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Selectivity slack in affine-SAT (`samplepaper.tex` lines 809–817): for $1 \le d \le n$,
the logarithmic speed-up $n - d$ is strictly below the subspace description size $n d + n$ with
exact slack $n d + d \ge n + 1$. -/
theorem affineSAT_selectivity_slack {n d : ℕ} (hd : d ≤ n) (hd1 : 1 ≤ d) :
    ((n - d : ℕ) : ℝ) + ((n * d + d : ℕ) : ℝ) = ((n * d + n : ℕ) : ℝ) ∧
    ((n - d : ℕ) : ℝ) < ((n * d + n : ℕ) : ℝ) := by
  have hNat : (n - d) + (n * d + d) = n * d + n := by omega
  have hPos : 0 < n * d + d := by nlinarith
  have hCast : ((n - d : ℕ) : ℝ) + ((n * d + d : ℕ) : ℝ) = ((n * d + n : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hPosReal : (0 : ℝ) < ((n * d + d : ℕ) : ℝ) := by exact_mod_cast hPos
  exact ⟨hCast, by linarith⟩

/-- Joint intended-domain witness for Definition 2 on the infinite
affine-SAT class $\Class_{n, V}$ (`samplepaper.tex` lines 774–808): with exact read-only
restoration ($\Delta_K^{\mathrm{cycle}} = 0$, $S_{\mathrm{post}} = \idle(\Alg_{\mathrm{cat}})$),
transfer margin $\delta = 1$, and positive structural information $\eta > 0$. -/
theorem affineSAT_isAlgorithmicCatalyst {n d : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool)
    (hd : d < n) (hn : 0 < n)
    (hInf : (affineSATTaskClass V offset basis).instances.Infinite)
    (Fexec Fadapt c : ℝ) (hFexec : 1 ≤ Fexec) (hFadapt : 1 ≤ Fadapt)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (prefixComplexity (encodeAffineBasis n d offset basis) : ℝ) -
      (prefixSelfConst : ℝ)) :
    let C := affineSATTaskClass V offset basis
    let desc := encodeAffineBasis n d offset basis
    let Hex := Substrate.mk desc Fexec hFexec
    let Had := Substrate.mk desc Fadapt hFadapt
    let Sys₀ := CompSystem.mk ⟨[], []⟩ ⟨[], Fexec, hFexec⟩ Had
    let SysCat := CompSystem.mk ⟨desc, desc⟩ Hex Had
    let N : CompSystem → Finset CNFFormula → ℝ :=
      fun Sys T ↦ if Sys.alg.code = desc then affineSATCatalystNop d n T.card
        else affineSATBaselineNop n T.card
    IsAlgorithmicCatalyst C Sys₀ SysCat (fun _ _ ↦ 1) N desc 0 0 c 1 η := by
  intro C desc Hex Had Sys₀ SysCat N
  have hCodeNe : ([] : List Bool) ≠ desc := by
    intro hEq
    have hLen := congrArg List.length hEq
    dsimp [desc] at hLen
    rw [encodeAffineBasis_def, length_selfDelim] at hLen
    simp at hLen
  have hN₀ : ∀ T : Finset CNFFormula, N Sys₀ T = affineSATBaselineNop n T.card := by
    intro T
    simp only [N, Sys₀, hCodeNe, ↓reduceIte]
  have hNCat : ∀ T : Finset CNFFormula, N SysCat T = affineSATCatalystNop d n T.card := by
    intro T
    simp only [N, SysCat, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ rfl, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
    · rw [hNCat, affineSATCatalystNop_def]
      have hk : (0 : ℝ) < (T.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    · rw [hNCat, hN₀, affineSATCatalystNop_def, affineSATBaselineNop_def]
      have hk : (0 : ℝ) < (T.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow : (2 : ℝ) ^ d < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) hd
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hk) hn'
  · exact (HasBoundedReconfiguration.zero_iff SysCat desc 0 c).mpr ⟨rfl, le_rfl⟩
  · refine ⟨hInf, one_pos, hη_pos, ?_, ?_⟩
    · have : (unboundedTasksFilter C).NeBot := unboundedTasksFilter_neBot hInf
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_isClassTask_unboundedTasksFilter C] with T' hT'
      rw [hN₀, hNCat,
        affineSATSpeedup_eq_two_pow (le_of_lt hd) hn
          (Finset.card_pos.mpr (isClassTask_iff.mp hT').1)]
      have h1 : 1 ≤ n - d := Nat.sub_pos_of_lt hd
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n - d) := pow_le_pow_right₀ (by norm_num) h1
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · have hSelf : (prefixComplexityCond desc desc : ℝ) ≤ (prefixSelfConst : ℝ) := by
        exact_mod_cast prefixComplexityCond_self_le desc
      change (prefixComplexityCond desc desc : ℝ) ≤ (prefixComplexity desc : ℝ) - η
      linarith

/-- Unconditional intended-domain non-vacuity witness for `IsAlgorithmicCatalyst` on a concrete
infinite affine-SAT class $\Class_{n, V}$ ($n \ge 2$, $d = 1 < n$): constructs explicit
$(n, V, \Phi \in \Class_{n, V}, \eta > 0)$ with $\Phi$ satisfiable, $\Class_{n, V}$ infinite,
and $\dim_{\mathrm{ZMod}\ 2} V = 1$. -/
theorem affineSAT_exists_nondegenerate_catalyst :
    ∃ (n : ℕ) (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
      (offset : Fin n → Bool) (basis : Fin 1 → Fin n → Bool)
      (Φ : CNFFormula) (Sys₀ SysCat : CompSystem)
      (N : CompSystem → Finset CNFFormula → ℝ)
      (Spost : List Bool) (η : ℝ),
      1 < n ∧
      Module.finrank (ZMod 2) V.direction = 1 ∧
      Φ ∈ (affineSATTaskClass V offset basis).instances ∧
      (∃ τ : Fin n → Bool, CNFFormula.Satisfies (finAssignToNat τ) Φ) ∧
      (affineSATTaskClass V offset basis).instances.Infinite ∧
      0 < η ∧
      IsAlgorithmicCatalyst (affineSATTaskClass V offset basis)
        Sys₀ SysCat (fun _ _ ↦ 1) N Spost 0 0 1 1 η := by
  classical
  let S : Finset (List Bool) := (finite_prefixComplexity_le prefixSelfConst).toFinset
  let M : ℕ := S.sup List.length + 1
  let n : ℕ := max 2 M
  have hn_gt1 : 1 < n := lt_of_lt_of_le (by norm_num) (le_max_left 2 M)
  have hn_pos : 0 < n := lt_trans zero_lt_one hn_gt1
  let offset : Fin n → Bool := fun _ ↦ false
  let basis : Fin 1 → Fin n → Bool := fun _ i ↦ decide (i.1 = 0)
  let bvec : Fin n → ZMod 2 := assignToVec (basis 0)
  let V : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    AffineSubspace.mk' 0 (Submodule.span (ZMod 2) {bvec})
  let x₀ : Fin n := ⟨0, hn_pos⟩
  have hbvec_ne : bvec ≠ 0 := by
    intro h0
    have hval := congrArg (fun f ↦ f x₀) h0
    simp [bvec, basis, assignToVec_apply, boolToZMod2_def, x₀] at hval
  have hDir : V.direction = Submodule.span (ZMod 2) {bvec} := by simp [V]
  have hV_dim : Module.finrank (ZMod 2) V.direction = 1 := by
    rw [hDir, finrank_span_singleton hbvec_ne]
  let cls : CNFFormula :=
    (List.finRange n).filterMap fun i ↦
      if i.1 = 0 then none else some [(i.1, false), (i.1, false), (i.1, false)]
  let Φ : CNFFormula := cls
  have hΦ_three : IsThreeSATOn n Φ := by
    intro c hc
    simp only [Φ, cls, List.mem_filterMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨i, hi⟩
    split_ifs at hi with h0
    cases hi
    refine ⟨rfl, fun lit hlit ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
    rcases hlit with rfl | rfl | rfl <;> exact i.isLt
  have hΦ_match : MatchesAffineSubspace V Φ := by
    refine ⟨hΦ_three, fun τ ↦ ?_⟩
    have hsat_iff : CNFFormula.Satisfies (finAssignToNat τ) Φ ↔
        ∀ i : Fin n, i.1 ≠ 0 → τ i = false := by
      rw [CNFFormula.satisfies_iff]
      simp only [Φ, cls, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · intro h i hi
        have hc := h [(i.1, false), (i.1, false), (i.1, false)] ⟨i, by simp [hi]⟩
        simp only [Clause.satisfies_iff, Literal.satisfies_iff, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_left, or_self] at hc
        rwa [finAssignToNat_lt τ i.isLt] at hc
      · rintro h c ⟨i, hi⟩
        split_ifs at hi with h0
        cases hi
        rw [Clause.satisfies_iff]
        refine ⟨(i.1, false), by simp, ?_⟩
        rw [Literal.satisfies_iff, finAssignToNat_lt τ i.isLt]
        exact h i h0
    rw [hsat_iff]
    have hV_iff : assignToVec τ ∈ V ↔ ∀ i : Fin n, i.1 ≠ 0 → τ i = false := by
      simp only [V, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩ i hi
        have hi0 := congrFun ha i
        simp only [Pi.smul_apply, smul_eq_mul, bvec, assignToVec_apply, basis] at hi0
        have hbi : boolToZMod2 (decide (i.1 = 0)) = 0 := by simp [hi, boolToZMod2_def]
        rw [hbi, mul_zero] at hi0
        cases hτi : τ i
        · rfl
        · rw [hτi] at hi0
          simp [boolToZMod2_def] at hi0
      · intro h
        refine ⟨boolToZMod2 (τ x₀), ?_⟩
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, bvec, assignToVec_apply, basis]
        by_cases h0 : i.1 = 0
        · have hi_eq : i = x₀ := Fin.ext h0
          subst hi_eq
          have hdec : decide ((x₀ : ℕ) = 0) = true := decide_eq_true h0
          rw [hdec]
          simp only [boolToZMod2_def, ↓reduceIte, mul_one]
        · have hτi := h i h0
          simp [hτi, h0, boolToZMod2_def]
    exact hV_iff.symm
  have hΦ_sat : ∃ τ : Fin n → Bool, CNFFormula.Satisfies (finAssignToNat τ) Φ := by
    refine ⟨fun _ ↦ false, ?_⟩
    rw [CNFFormula.satisfies_iff]
    intro c hc
    simp only [Φ, cls, List.mem_filterMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨i, hi⟩
    split_ifs at hi with h0
    cases hi
    rw [Clause.satisfies_iff]
    exact ⟨(i.1, false), by simp, by rw [Literal.satisfies_iff, finAssignToNat_lt _ i.isLt]⟩
  have hInf : (affineSATTaskClass V offset basis).instances.Infinite :=
    affineSATTaskClass_infinite V offset basis hn_pos hΦ_match
  let desc := encodeAffineBasis n 1 offset basis
  have hdesc_len : prefixSelfConst < prefixComplexity desc := by
    have hraw_len := length_rawAffineBasis n 1 offset basis
    have hlen_ge : 2 * M ≤ desc.length := by
      rw [show desc = encodeAffineBasis n 1 offset basis from rfl, encodeAffineBasis_def,
        length_selfDelim, hraw_len]
      omega
    have hnot : desc ∉ S := by
      intro hmem
      have hle : desc.length ≤ S.sup List.length := Finset.le_sup (f := List.length) hmem
      omega
    have hnot_set : desc ∉ {x : List Bool | prefixComplexity x ≤ prefixSelfConst} := by
      simpa [S, Set.Finite.mem_toFinset] using hnot
    exact Nat.lt_of_not_ge hnot_set
  have hη_pos : (0 : ℝ) < (prefixComplexity desc : ℝ) - (prefixSelfConst : ℝ) := by
    have h1 : (prefixSelfConst : ℝ) < (prefixComplexity desc : ℝ) := by exact_mod_cast hdesc_len
    linarith
  let Hex := Substrate.mk desc 1 le_rfl
  let Had := Substrate.mk desc 1 le_rfl
  let Sys₀ := CompSystem.mk ⟨[], []⟩ ⟨[], 1, le_rfl⟩ Had
  let SysCat := CompSystem.mk ⟨desc, desc⟩ Hex Had
  let N : CompSystem → Finset CNFFormula → ℝ :=
    fun Sys T ↦ if Sys.alg.code = desc then affineSATCatalystNop 1 n T.card
      else affineSATBaselineNop n T.card
  exact ⟨n, V, offset, basis, Φ, Sys₀, SysCat, N, desc,
    (prefixComplexity desc : ℝ) - (prefixSelfConst : ℝ),
    hn_gt1, hV_dim, hΦ_match, hΦ_sat, hInf, hη_pos,
    affineSAT_isAlgorithmicCatalyst V offset basis hn_gt1 hn_pos hInf 1 1 1 le_rfl le_rfl
      hη_pos le_rfl⟩

/-- Uniqueness of affine subspace determination (`samplepaper.tex` lines 824–826): if $d + 1$
affinely independent points $v_0, \dots, v_d \in V$ belong to a $d$-dimensional affine subspace
$V \subseteq (\mathrm{ZMod}\ 2)^n$, then $\mathrm{affineSpan}\ (\mathrm{ZMod}\ 2)\
(\mathrm{Set.range}\ v) = V$. -/
theorem affineSAT_unique_of_affineIndependent {n d : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hFin : Module.finrank (ZMod 2) V.direction = d)
    (v : Fin (d + 1) → Fin n → ZMod 2)
    (hv_mem : ∀ i, v i ∈ V)
    (hv_ind : AffineIndependent (ZMod 2) v) :
    affineSpan (ZMod 2) (Set.range v) = V := by
  have hle : affineSpan (ZMod 2) (Set.range v) ≤ V :=
    affineSpan_le.mpr (Set.range_subset_iff.mpr hv_mem)
  have hDirLe : (affineSpan (ZMod 2) (Set.range v)).direction ≤ V.direction :=
    AffineSubspace.direction_le hle
  have hFinDom : Module.Finite (ZMod 2) V.direction := Module.Finite.of_injective
    V.direction.subtype Subtype.val_injective
  have hDirFin : Module.finrank (ZMod 2) (affineSpan (ZMod 2) (Set.range v)).direction = d := by
    rw [direction_affineSpan]
    exact hv_ind.finrank_vectorSpan (Fintype.card_fin (d + 1))
  have hDirEq : (affineSpan (ZMod 2) (Set.range v)).direction = V.direction :=
    Submodule.eq_of_le_of_finrank_eq hDirLe (hDirFin.trans hFin.symm)
  exact AffineSubspace.ext_of_direction_eq hDirEq
    ⟨v 0, subset_affineSpan _ _ ⟨0, rfl⟩, hv_mem 0⟩

/-- **Equation (20)**: affine-SAT adaptation energy lower bound wired
directly from Theorem 2 (`adaptationEnergy_ge_of_reversibleSim`): when the post-adaptation
substrate carries mutual information $\mu \ge nd + n - r_{\mathrm{log}}$,
$$\Eadapt \ge \Fover(\Hw_{\mathrm{adapt,cat}}) \, \Erasure \,
  \bigl[nd + n - \MutInfo(\mathcal{D} : \sigma(\Class_{n,d})) -
    (r_{\mathrm{log}} + c_U)\bigr]_+.$$ -/
theorem affineSAT_adaptationEnergy_ge {n d : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (offset : Fin n → Bool) (basis : Fin d → Fin n → Bool)
    (Hadapt : Substrate) (sim : ReversibleAdaptationSim)
    {S₀ D adv S : List Bool} {c₀ : ℕ} {Eadapt Herase c rLog : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf :
      prefixComplexityCond (affineSATTaskClass V offset basis).descriptor D ≤
      prefixComplexityCond (affineSATTaskClass V offset basis).descriptor
        (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hMu : ((n * d + n : ℕ) : ℝ) - rLog ≤
      prefixMutualInfoReal S (affineSATTaskClass V offset basis).descriptor)
    (hFloor : energyFloor Hadapt Herase c ≤ Eadapt) :
    Hadapt.overhead * c *
      posPart (((n * d + n : ℕ) : ℝ) -
        prefixMutualInfoReal D (affineSATTaskClass V offset basis).descriptor -
        (rLog + ((sim.univConst + c₀ : ℕ) : ℝ))) ≤ Eadapt := by
  have hThm2 := adaptationEnergy_ge_of_reversibleSim (affineSATTaskClass V offset basis) Hadapt sim
    hc hHerase hS hCondUninf hAdv hFloor
  have hMono :
      posPart (((n * d + n : ℕ) : ℝ) -
        prefixMutualInfoReal D (affineSATTaskClass V offset basis).descriptor -
        (rLog + ((sim.univConst + c₀ : ℕ) : ℝ))) ≤
      posPart (prefixMutualInfoReal S (affineSATTaskClass V offset basis).descriptor -
        prefixMutualInfoReal D (affineSATTaskClass V offset basis).descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) :=
    posPart_mono (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_left hMono (mul_nonneg Hadapt.overhead_nonneg hc)) hThm2

end AffineSATExample

/-! ### Section 3: Catalytic Computation as a Limit -/

section CatalyticComputationLimit

/-- **Proposition 1 (`\label{prop:cc-limit}`, Part 1 — Exact restoration)**: in the
zero-reconfiguration regime $\Delta_K^{\mathrm{cycle}} = 0$, bounded reconfiguration holds if and
only if $S_{\mathrm{post}} = \idle(\Alg_{\mathrm{cat}})$ bit-exactly (recovering the
Buhrman–Cleve–Koucký–Loff–Speelman catalytic-tape restoration condition) and $0 \le \Erestore$;
moreover, exact restoration with $\Erestore = 0$ is realized on every `CompSystem`. -/
theorem ccLimit_exact_restoration (SysCat : CompSystem) (Spost : List Bool) (Erestore c : ℝ) :
    (HasBoundedReconfiguration SysCat Spost 0 Erestore c ↔
      Spost = SysCat.alg.idle ∧ 0 ≤ Erestore) ∧
    HasBoundedReconfiguration SysCat SysCat.alg.idle 0 0 c :=
  ⟨HasBoundedReconfiguration.zero_iff SysCat Spost Erestore c,
    (HasBoundedReconfiguration.zero_iff SysCat SysCat.alg.idle 0 c).mpr ⟨rfl, le_rfl⟩⟩

/-- **Proposition 1 (`\label{prop:cc-limit}`, Part 2 — Constant-descriptor $O(1)$ selectivity
bound)**: when $\sigma(\Class)$ has constant length $|\sigma(\Class)| \le L$, Theorem 1
(`structural_selectivity_minSearchCost`) bounds $\log_2 \Gamma(\Task)$ by the constant
$L + 2\lfloor \log_2 L \rfloor + c_{\mathrm{log}} + c_{\mathrm{model}}$, imposing no
asymptotic constraint on catalytic computation speed-up. -/
theorem ccLimit_selectivity_bound {α : Type*} (model : UniversalSearchCostModel α)
    (C : TaskClass α) (S : List Bool) (T : Finset α) {L : ℕ}
    (hLen : C.descriptor.length ≤ L) :
    Real.logb 2 (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T)) ≤
      ((L + 2 * Nat.log2 L + prefixLogConst : ℕ) : ℝ) + model.univConst := by
  have hSel := (structural_selectivity_minSearchCost model C S T).2
  have hMuLe := prefixMutualInfoReal_le_prefixComplexity S C.descriptor
  have hLogMono : Nat.log2 C.descriptor.length ≤ Nat.log2 L := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hLen
  have hKLe : prefixComplexity C.descriptor ≤ L + 2 * Nat.log2 L + prefixLogConst := by
    have h1 := prefixComplexity_le_length_add_two_log_const C.descriptor
    omega
  have hKReal : (prefixComplexity C.descriptor : ℝ) ≤
      ((L + 2 * Nat.log2 L + prefixLogConst : ℕ) : ℝ) := by
    exact_mod_cast hKLe
  linarith

/-- **Proposition 1 (`\label{prop:cc-limit}`, Part 3 — Degeneration of Theorem 3)**:
in the zero-reconfiguration ($\Delta_K^{\mathrm{cycle}} = 0$, $\Erestore = 0$),
matched-substrate ($\Hw_{\mathrm{adapt,cat}} = \Hw_{\mathrm{exec,cat}}$), constant-descriptor
($|\sigma(\Class)| \le L$) regime, absorbing the constant-length descriptor bound
$c_{\sigma}(L) := L + 2\lfloor \log_2 L \rfloor + c_{\mathrm{log}} + c_{\mathrm{drop}}$ into the
additive constant causes Theorem 3's coupling bracket $[\log_2 \Gamma - \MutInfo(\mathcal{D} :
\sigma) - c_{\mathrm{tot}}]_+$ to vanish identically, so Equations (15) and (16) of Theorem 3
degenerate to the trivial bounds $0 \le \Eadapt$ and $0 \le N_{\mathrm{inf}}^*$. -/
theorem ccLimit_coupling_degenerates {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (SysCat : CompSystem)
    (sim : ReversibleAdaptationSim) (T : Finset α) {S₀ D adv : List Bool} {L c₀ : ℕ}
    {E01 Eadapt Herase c NinfStar : ℝ}
    (hSubEq : SysCat.adaptSubstrate = SysCat.execSubstrate)
    (hLen : C.descriptor.length ≤ L)
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = SysCat.execSubstrate.desc)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hFloor : energyFloor SysCat.adaptSubstrate Herase c ≤ Eadapt)
    (hNinf : 0 < NinfStar)
    (hSave : 0 < netPerQuerySavings E01
      (speedupFactor (model.minSearchCost C [] T)
        (model.minSearchCost C SysCat.execSubstrate.desc T)) 0)
    (hBreakEven : amortisedPerQueryEnergy E01
      (speedupFactor (model.minSearchCost C [] T)
        (model.minSearchCost C SysCat.execSubstrate.desc T)) 0 Eadapt NinfStar = E01) :
    let cTot : ℕ := c₀ + (L + 2 * Nat.log2 L + prefixLogConst + prefixDropCondConst)
    let Γ := speedupFactor (model.minSearchCost C [] T)
      (model.minSearchCost C SysCat.execSubstrate.desc T)
    posPart (Real.logb 2 Γ - prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + cTot : ℕ) : ℝ))) = 0 ∧
    (SysCat.execSubstrate.overhead * c *
      posPart (Real.logb 2 Γ - prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + cTot : ℕ) : ℝ))) ≤ Eadapt) ∧
    (0 : ℝ) ≤ Eadapt ∧
    ((SysCat.execSubstrate.overhead * c *
      posPart (Real.logb 2 Γ - prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + cTot : ℕ) : ℝ)))) /
      netPerQuerySavings E01 Γ 0 ≤ NinfStar) ∧
    (0 : ℝ) ≤ NinfStar := by
  intro cTot Γ
  have hCondUninf' : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + cTot := by
    dsimp [cTot]; omega
  have hSelConst := ccLimit_selectivity_bound model C SysCat.execSubstrate.desc T hLen
  have hDrop := neg_prefixDropCondConst_le_prefixMutualInfoReal D C.descriptor
  have hNonpos : Real.logb 2 Γ - prefixMutualInfoReal D C.descriptor -
      (model.univConst + ((sim.univConst + cTot : ℕ) : ℝ)) ≤ 0 := by
    dsimp [Γ, cTot]
    push_cast at hSelConst ⊢
    linarith
  have hBracketZero : posPart (Real.logb 2 Γ - prefixMutualInfoReal D C.descriptor -
      (model.univConst + ((sim.univConst + cTot : ℕ) : ℝ))) = 0 :=
    posPart_eq_zero_of_nonpos hNonpos
  have hThm3Adapt := coupling_adaptationEnergy_ge model C SysCat.adaptSubstrate sim T
    hc hHerase hS hCondUninf' hAdv hFloor
  have hThm3Break := coupling_breakEvenHorizon_ge model C SysCat.adaptSubstrate sim T
    hc hHerase hS hCondUninf' hAdv hFloor hNinf hSave hBreakEven
  rw [hSubEq] at hThm3Adapt hThm3Break
  have hEadaptNonneg : 0 ≤ Eadapt := by
    have h := hThm3Adapt
    rw [hBracketZero, mul_zero] at h
    exact h
  exact ⟨hBracketZero, hThm3Adapt, hEadaptNonneg, hThm3Break, le_of_lt hNinf⟩

end CatalyticComputationLimit

end Papers.arxiv_2604_20897

end
