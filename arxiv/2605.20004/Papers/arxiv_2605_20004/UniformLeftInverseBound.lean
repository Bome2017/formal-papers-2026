module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.UniformParametrixRemainder

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.OutputSupport
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# Uniform Left-Inverse Remainder Bounds for `divSchrodClassical`

Uniform-in-$(\gamma, q)$ $H^{-M} \to H^0$ remainder bounds for the quantized Borel-Ritt
parametrix `borelSepParamSymbol` applied to any bounded $L^2(\Omega)$ operator satisfying the
interior left-inverse PDE identity for $-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) +
q_{\mathrm{ext}}$ in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `factor_H0_of_symbol_le_neg_nat`: quantitative $H^{-M} \to H^0$ factorization and norm bound
  for any compactly supported symbol of order $d \le -M$.
* `tsupport_quantizeSchwartz_subset`: spatial output support localization for `quantizeSchwartz`.
* `exists_uniform_divSchrod_leftInverse_remainder_bound`: deterministic uniform $H^{-M} \to H^0$
  remainder factorization and norm bound `‖T‖ * C₁ + C₂` over all $(\gamma, q)$ satisfying
  `CNBoundsOn`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: uniform remainder estimates for
  localized interior parametrices of $(-\Delta + q)_D^{-1}$ and $(-\nabla\cdot\gamma\nabla)_D^{-1}$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Negative-Order Factorization, Support Localization, and `sharpTerm` Helpers -/

section Helpers

/-- Any compactly spatially supported symbol `a` of order `d ≤ -M` supported inside `K` factors
through `H^{-M} → H⁰` with operator norm bounded by a fixed constant multiple of finitely many
spatial seminorms of `a`. -/
theorem factor_H0_of_symbol_le_neg_nat {n : ℕ} {d : ℝ} (M : ℕ) (hd : d ≤ -(M : ℝ))
    (K : Compacts (CoordinateSpace n)) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ d) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) →
        ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d) ∘L
              a.quantizeSobolev ha 0 =
            R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_M‖ ≤ C * ∑ α ∈ t, Symbol.seminorm K α [] a := by
  obtain ⟨t, C, hC0, hC⟩ :=
    Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := d) K (-(M : ℝ))
  refine ⟨t, C, hC0, fun a ha haK ↦ ?_⟩
  let R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -(M : ℝ) - d) ∘L
      a.quantizeSobolev ha (-(M : ℝ))
  refine ⟨R_M, ?_, ?_⟩
  · ext u : 1
    simp only [R_M, ContinuousLinearMap.comp_apply]
    have hcomp := DFunLike.congr_fun
      (Symbol.inclusion_comp_quantizeSobolev ha (by linarith : -(M : ℝ) ≤ 0)) u
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, BesselPotentialSpace.inclusion_inclusion]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le _)
      (norm_nonneg _)).trans ?_
    simpa only [one_mul] using hC a ha haK

/-- If `a` vanishes spatially outside a closed set `K`, then `quantizeSchwartz a ha u` has
topological support contained in `K` for every compactly supported Schwartz function `u`. -/
theorem tsupport_quantizeSchwartz_subset {n : ℕ} {m : ℝ} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport)
    (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0)
    {u : 𝓢(CoordinateSpace n, ℂ)} (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)) :
    tsupport (quantizeSchwartz a ha u : CoordinateSpace n → ℂ) ⊆ K := by
  have hfun : (quantizeSchwartz a ha u : CoordinateSpace n → ℂ) =
      quantizeSchwartzValue a.coefficient u := funext (quantizeSchwartz_apply a ha u)
  rw [hfun]
  exact (TauCeti.tsupport_quantizeSchwartzValue_subset_iff hK
    (fun x _ ↦ a.continuous_coefficient_slice x)
    (fun x _ ↦ by
      obtain ⟨C, _, hC⟩ := a.exists_bound_coefficient_slice x
      exact ⟨C, m, hC⟩)).2 haK u hu

private lemma coefficient_sharpTerm_eq_zero_of_notMem {n : ℕ} {m₁ m₂ : ℝ}
    (a : Symbol n ℂ ℂ m₁) {b : Symbol n ℂ ℂ m₂} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (hbK : ∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0)
    (k : ℕ) {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [Symbol.coefficient_sharpTerm]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  have hzero : ∀ᶠ y in 𝓝 x, ∀ η, b.coefficient (y, η) = 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy η
    exact hbK y hy η
  rw [TauCeti.mixedDeriv_eq_zero_of_eventually hzero _ _, ContinuousLinearMap.comp_zero]

private lemma coefficient_sharpTerm_sum_right {n : ℕ} {m₁ m₂ : ℝ} {ι : Type*} (s : Finset ι)
    (a : Symbol n ℂ ℂ m₁) (b : ι → Symbol n ℂ ℂ m₂) (k : ℕ) (x ξ : CoordinateSpace n) :
    (a.sharpTerm (∑ j ∈ s, b j) k).coefficient (x, ξ) =
      ∑ j ∈ s, (a.sharpTerm (b j) k).coefficient (x, ξ) := by
  classical
  rw [Symbol.coefficient_sharpTerm]
  simp_rw [Symbol.coefficient_sharpTerm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsum : TauCeti.mixedDeriv (List.ofFn w) [] (∑ j ∈ s, b j).coefficient x ξ =
      ∑ j ∈ s, TauCeti.mixedDeriv (List.ofFn w) [] (b j).coefficient x ξ := by
    rw [Symbol.coefficient_sum, TauCeti.mixedDeriv_sum (fun j _ ↦ (b j).contDiff_coefficient)]
  rw [hsum]
  clear hsum
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ContinuousLinearMap.comp_add, smul_add]
    rw [ih]

/-- Left multiplication on `H^s` intertwines `SchwartzMap.toBesselPotentialSpaceCLM`. -/
theorem smulLeftCLM_toBesselPotentialSpaceCLM' {n : ℕ} (s : ℝ)
    (φ ψ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) ψ) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]

/-- Left multiplication by `ψ` fixes left multiplication by `η` on `H^0` when `ψ * η = η`. -/
theorem smulLeftCLM_comp_smulLeftCLM_test {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (ψ η : 𝓓(Ω, ℝ)) (h : ∀ y, ψ y * η y = η y) :
    BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC ψ) ∘L
        BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC η) =
      BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC η) := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (testToSchwartzC η).hasTemperateGrowth (testToSchwartzC ψ).hasTemperateGrowth]
  have hmul : ((testToSchwartzC η : CoordinateSpace n → ℂ) *
      (testToSchwartzC ψ : CoordinateSpace n → ℂ)) =
      (testToSchwartzC η : CoordinateSpace n → ℂ) := by
    ext x
    simp [mul_comm, ← Complex.ofReal_mul, h x]
  rw [hmul]

/-- Left symbol composition by `L₀` bounds any `(α, β)` seminorm by finitely many seminorms. -/
theorem exists_seminorm_comp_left_le {n : ℕ} {m₁ m₂ : ℝ}
    (K : Compacts (CoordinateSpace n)) (L₀ : Symbol n ℂ ℂ m₁) (α β : List (Fin n)) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a : Symbol n ℂ ℂ m₂,
        Symbol.seminorm K α β (L₀.comp a) ≤ C * ∑ p ∈ t, Symbol.seminorm K p.1 p.2 a := by
  classical
  let t : Finset (List (Fin n) × List (Fin n)) :=
    (α.sublists'.revzip.map Prod.snd).toFinset ×ˢ (β.sublists'.revzip.map Prod.snd).toFinset
  let C : ℝ := (β.sublists'.revzip.map fun r ↦
    (α.sublists'.revzip.map fun s ↦ Symbol.seminorm K s.1 r.1 L₀).sum).sum
  have hC0 : 0 ≤ C := List.sum_nonneg fun _ hr ↦ by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr
    exact List.sum_nonneg fun _ hs ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hs
      exact apply_nonneg _ _
  refine ⟨t, C, hC0, fun a ↦ (Symbol.seminorm_comp_le K α β L₀ a).trans ?_⟩
  let SA := ∑ p ∈ t, Symbol.seminorm K p.1 p.2 a
  have hterm : ∀ r ∈ β.sublists'.revzip, ∀ s ∈ α.sublists'.revzip,
      Symbol.seminorm K s.1 r.1 L₀ * Symbol.seminorm K s.2 r.2 a ≤
        Symbol.seminorm K s.1 r.1 L₀ * SA := fun r hr s hs ↦ by
    have hmem : (s.2, r.2) ∈ t := Finset.mem_product.2
      ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩),
        List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩)⟩
    have hle : Symbol.seminorm K s.2 r.2 a ≤ SA :=
      Finset.single_le_sum (f := fun p : List (Fin n) × List (Fin n) ↦
        Symbol.seminorm K p.1 p.2 a) (fun _ _ ↦ apply_nonneg _ _) hmem
    exact mul_le_mul_of_nonneg_left hle (apply_nonneg _ _)
  have hrow : ∀ r ∈ β.sublists'.revzip,
      (α.sublists'.revzip.map fun s ↦
        Symbol.seminorm K s.1 r.1 L₀ * Symbol.seminorm K s.2 r.2 a).sum ≤
        (α.sublists'.revzip.map fun s ↦ Symbol.seminorm K s.1 r.1 L₀).sum * SA := fun r hr ↦ by
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun s hs ↦ hterm r hr s hs
  rw [show C * SA = (β.sublists'.revzip.map fun r ↦
      (α.sublists'.revzip.map fun s ↦ Symbol.seminorm K s.1 r.1 L₀).sum * SA).sum from by
    dsimp only [C]; rw [← List.sum_map_mul_right]]
  exact List.sum_le_sum fun r hr ↦ hrow r hr

end Helpers

/-! ### 2. Inner and Outer Remainder Constructions and Uniform Bound -/

section UniformBound

/-- Left composition symbol of the divergence-Schrödinger operator with the partial parametrix. -/
def divSchrodLeftSym {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (M : ℕ) :
    Symbol n ℂ ℂ 0 :=
  ∑ k ∈ Finset.range 3,
    Symbol.inclusion (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm
          (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (M + 1)) k)

/-- The symbol `divSchrodLeftSym` vanishes spatially outside `tsupport η`. -/
theorem coefficient_divSchrodLeftSym_eq_zero_of_notMem {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η η_ext : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (γ : SmoothPosConductivity Ω)
    (q : SmoothNonnegPotential Ω) (M : ℕ) {x : CoordinateSpace n}
    (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ)) (ξ : CoordinateSpace n) :
    (divSchrodLeftSym η η_ext χ₀ γ q M).coefficient (x, ξ) = 0 := by
  rw [divSchrodLeftSym, Symbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Symbol.coefficient_inclusion]
  exact coefficient_sharpTerm_eq_zero_of_notMem _ (isClosed_tsupport _)
    (fun y hy ζ ↦ coefficient_sepParamPartialSum_eq_zero_of_notMem _ η χ₀ (M + 1) hy ζ) k hx ξ

/-- Uniform seminorm bound for `divSchrodLeftSym` over coefficients satisfying `CNBoundsOn`. -/
theorem exists_seminorm_divSchrodLeftSym_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K : Compacts (CoordinateSpace n))
    {η η_ext : 𝓓(Ω, ℝ)} (hK_sub : (K : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M : ℕ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
      CNBoundsOn hΩ γ q c₀ G Q →
      Symbol.seminorm K α β (divSchrodLeftSym η η_ext χ₀ γ q M) ≤ C := by
  choose t_k C_k hCk0 hCk using fun k : ℕ ↦
    exists_seminorm_sharpTerm_divSchrod_le hΩ K hK_sub hc₀ hG hQ α β k (-2 : ℝ)
  let B := coeffBoundTable (n := n) c₀ G Q
  have hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  choose C_j hCj0 hCj using fun (j : ℕ) (p : List (Fin n) × List (Fin n)) ↦
    exists_seminorm_sepParamSymbol_le K η χ₀ j p.1 p.2 B hB
  let C_part : List (Fin n) × List (Fin n) → ℝ := fun p ↦ ∑ j ∈ Finset.range (M + 1), C_j j p
  have hCpart0 : ∀ p, 0 ≤ C_part p :=
    fun p ↦ Finset.sum_nonneg fun j _ ↦ hCj0 j p
  let C := ∑ k ∈ Finset.range 3, C_k k * ∑ p ∈ t_k k, C_part p
  refine ⟨C, Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hCk0 k) (Finset.sum_nonneg fun p _ ↦ hCpart0 p), fun {γ q} hCN ↦ ?_⟩
  rw [divSchrodLeftSym]
  refine (seminorm_finset_sum_le K α β _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Symbol.seminorm_inclusion_le _ K α β _).trans ?_
  refine (hCk k hCN (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (M + 1))).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (hCk0 k)
  rw [sepParamPartialSum_eq_sum]
  refine (seminorm_finset_sum_le K p.1 p.2 _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (Symbol.seminorm_inclusion_le _ K p.1 p.2 _).trans
    (hCj j p (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN))

/-- First high-frequency inner remainder symbol of order `-M` from terms with `j + k ≥ M + 1`. -/
def innerRemHi1 {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (M : ℕ) :
    Symbol n ℂ ℂ (-(M : ℝ)) :=
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1),
    if hjk : M + 1 ≤ j + k then
      Symbol.inclusion
        (by have hjk' : (M : ℝ) + 1 ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hjk
            linarith)
        (L₀.comp (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k))
    else 0

/-- Second high-frequency inner remainder symbol of order `-M` (`i + j + k ≥ M + 1`). -/
def innerRemHi2 {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (M : ℕ) :
    Symbol n ℂ ℂ (-(M : ℝ)) :=
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1),
    if j + k < M + 1 then
      ∑ i ∈ Finset.range 3,
        if hijk : M + 1 ≤ i + j + k then
          Symbol.inclusion
            (by have hijk' : (M : ℝ) + 1 ≤ (i : ℝ) + (j : ℝ) + (k : ℝ) := by exact_mod_cast hijk
                linarith)
            (L₀.comp ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k))
        else 0
    else 0

/-- The combined high-frequency inner remainder symbol vanishes outside `tsupport η₁`. -/
theorem coefficient_innerRemHi_eq_zero_of_notMem {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (M : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η₁ : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (-(innerRemHi1 η₁ η η_ext χ₀ γ q M + innerRemHi2 η₁ η χ₀ γ q M)).coefficient (x, ξ) = 0 := by
  have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hL₀ : ∀ (d : ℝ) (a : Symbol n ℂ ℂ d),
      ((Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)).comp a).coefficient (x, ξ) = 0 :=
    fun d a ↦ by simp [Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz, hη₁]
  have h1 : (innerRemHi1 η₁ η η_ext χ₀ γ q M).coefficient (x, ξ) = 0 := by
    rw [innerRemHi1, Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · rw [Symbol.coefficient_inclusion]; exact hL₀ _ _
    · simp
  have h2 : (innerRemHi2 η₁ η χ₀ γ q M).coefficient (x, ξ) = 0 := by
    rw [innerRemHi2, Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · rw [Symbol.coefficient_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hijk
      · rw [Symbol.coefficient_inclusion]; exact hL₀ _ _
      · simp
    · simp
  simp [h1, h2]

/-- Uniform seminorm bound for the high-frequency inner remainder symbol under `CNBoundsOn`. -/
theorem exists_seminorm_innerRemHi_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K : Compacts (CoordinateSpace n))
    {η₁ η η_ext : 𝓓(Ω, ℝ)} (hK_sub : (K : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M : ℕ) (α : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
      CNBoundsOn hΩ γ q c₀ G Q →
      Symbol.seminorm K α []
        (-(innerRemHi1 η₁ η η_ext χ₀ γ q M + innerRemHi2 η₁ η χ₀ γ q M)) ≤ C := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let B := coeffBoundTable (n := n) c₀ G Q
  have hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  have hbd1 : ∀ (k j : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K α []
          (L₀.comp ((divSchrodClassical (smoothExtConductivity γ η_ext)
            (smoothExtPotential q η_ext) (contDiff_smoothExtConductivity γ η_ext)
            (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k)) ≤ C := fun k j ↦ by
    obtain ⟨t₀, C₀, hC₀0, hL⟩ :=
      exists_seminorm_comp_left_le (m₂ := 2 + (-2 - (j : ℝ)) - k) K L₀ α []
    choose t_p C_p hCp0 hCp using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sharpTerm_divSchrod_le hΩ K hK_sub hc₀ hG hQ p.1 p.2 k (-2 - (j : ℝ))
    choose C_r hCr0 hCr using fun q_idx : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sepParamSymbol_le K η χ₀ j q_idx.1 q_idx.2 B hB
    refine ⟨C₀ * ∑ p ∈ t₀, C_p p * ∑ q_idx ∈ t_p p, C_r q_idx,
      mul_nonneg hC₀0 (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (hCp0 p) (Finset.sum_nonneg fun q_idx _ ↦ hCr0 q_idx)), fun {γ q} hCN ↦ ?_⟩
    refine (hL _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hC₀0)
    refine (hCp p hCN _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q_idx _ ↦ ?_)
      (hCp0 p))
    exact hCr q_idx (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN)
  have hbd2 : ∀ (k j i : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K α []
          (L₀.comp ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k)) ≤ C := fun k j i ↦ by
    obtain ⟨t₀, C₀, hC₀0, hL⟩ :=
      exists_seminorm_comp_left_le (m₂ := 2 - (i : ℝ) + (-2 - (j : ℝ)) - k) K L₀ α []
    choose t_a t_b C_st hCst0 hst using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sharpTerm_le (n := n) k (2 - (i : ℝ)) (-2 - (j : ℝ)) K p.1 p.2
    choose C_a hCa0 hCa using fun (p : List (Fin n) × List (Fin n)) ↦
      exists_seminorm_pCutSymbol_le K η χ₀ i p.1 p.2 B hB
    choose C_b hCb0 hCb using fun (p : List (Fin n) × List (Fin n)) ↦
      exists_seminorm_sepParamSymbol_le K η χ₀ j p.1 p.2 B hB
    refine ⟨C₀ * ∑ p ∈ t₀, C_st p * (∑ p₁ ∈ t_a p, C_a p₁) * (∑ p₂ ∈ t_b p, C_b p₂),
      mul_nonneg hC₀0 (Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hCst0 p)
        (Finset.sum_nonneg fun p₁ _ ↦ hCa0 p₁)) (Finset.sum_nonneg fun p₂ _ ↦ hCb0 p₂)),
      fun {γ q} hCN ↦ ?_⟩
    refine (hL _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hC₀0)
    refine (hst p _ _).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ ↦
      hCa p₁ (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN)) (hCst0 p))
      (Finset.sum_le_sum fun p₂ _ ↦
        hCb p₂ (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN))
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
      (mul_nonneg (hCst0 p) (Finset.sum_nonneg fun p₁ _ ↦ hCa0 p₁))
  choose C₁ hC₁0 hC₁ using hbd1
  choose C₂ hC₂0 hC₂ using hbd2
  let S₁ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), C₁ k j
  let S₂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range 3, C₂ k j i
  refine ⟨S₁ + S₂, add_nonneg
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hC₁0 k j)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ hC₂0 k j i), fun {γ q} hCN ↦ ?_⟩
  rw [map_neg_eq_map]
  refine (map_add_le_add (Symbol.seminorm K α []) _ _).trans (add_le_add ?_ ?_)
  · rw [innerRemHi1]
    refine (seminorm_finset_sum_le K α [] _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (seminorm_finset_sum_le K α [] _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · exact (Symbol.seminorm_inclusion_le _ K α [] _).trans (hC₁ k j hCN)
    · simpa using hC₁0 k j
  · rw [innerRemHi2]
    refine (seminorm_finset_sum_le K α [] _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (seminorm_finset_sum_le K α [] _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · refine (seminorm_finset_sum_le K α [] _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      split_ifs
      · exact (Symbol.seminorm_inclusion_le _ K α [] _).trans (hC₂ k j i hCN)
      · simpa using hC₂0 k j i
    · simpa using Finset.sum_nonneg fun i _ ↦ hC₂0 k j i

/-- At frequencies `‖ξ‖ ≥ 5`, the inner remainder agrees with `-(innerRemHi1 + innerRemHi2)`. -/
theorem innerRem_agree_highFreq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {η₁ η η_ext : 𝓓(Ω, ℝ)}
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {γ : SmoothPosConductivity Ω}
    {q : SmoothNonnegPotential Ω} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_lo : ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) (M : ℕ)
    (x ξ : CoordinateSpace n) (hξ : 5 ≤ ‖ξ‖) :
    (Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁) -
        Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
          ((Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)).comp
            (divSchrodLeftSym η η_ext χ₀ γ q M))).coefficient (x, ξ) =
      (-(innerRemHi1 η₁ η η_ext χ₀ γ q M + innerRemHi2 η₁ η χ₀ γ q M)).coefficient (x, ξ) := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let L_sym := divSchrodLeftSym η η_ext χ₀ γ q M
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  by_cases hx : x ∈ tsupport (η₁ : CoordinateSpace n → ℝ)
  · have hx_η : x ∈ interior {z | η z = 1} := hη₁_sub hx
    have hx_tη : x ∈ tsupport (η : CoordinateSpace n → ℝ) :=
      subset_tsupport _ (by rw [Function.mem_support, interior_subset hx_η]; exact one_ne_zero)
    have hx_ext : x ∈ interior {z | η_ext z = 1} := hη_sub hx_tη
    have hξ4 : 4 < ‖ξ‖ := by linarith
    have hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0 := fun z ↦
      (lt_of_lt_of_le (lt_min one_pos hc₀)
        (smoothExtConductivity_lower γ η_ext hη_ext_rng hc₀ hγ_lo z)).ne'
    have hp : P.principal.IsElliptic :=
      isElliptic_principal_divSchrodClassical _ _ _ _ hγ_ne
    let S₁ : ℂ →L[ℂ] ℂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1),
      if M + 1 ≤ j + k then
        (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient
          (x, ξ)
      else 0
    let S₂ : ℂ →L[ℂ] ℂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1),
      if j + k < M + 1 then
        ∑ i ∈ Finset.range 3, if M + 1 ≤ i + j + k then
          ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
        else 0
      else 0
    have hL_exp : L_sym.coefficient (x, ξ) = ∑ k ∈ Finset.range 3,
        ∑ j ∈ Finset.range (M + 1),
          (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient
            (x, ξ) := by
      dsimp only [L_sym]
      rw [divSchrodLeftSym, Symbol.coefficient_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_inclusion, sepParamPartialSum_eq_sum, coefficient_sharpTerm_sum_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Symbol.coefficient_sharpTerm, Symbol.coefficient_sharpTerm]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have heq : (Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg j))
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j)).coefficient =
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j).coefficient := by
        ext z; simp [Symbol.coefficient_inclusion]
      rw [heq]
    have hS_sub : L_sym.coefficient (x, ξ) - S₁ =
        ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
          ∑ i ∈ Finset.range 3,
            ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
          else 0 := by
      rw [hL_exp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j + k < M + 1
      · have hnot : ¬(M + 1 ≤ j + k) := by omega
        simp only [hjk, hnot, ↓reduceIte, sub_zero]
        exact sharpTerm_divSchrod_eq_sum_pCutSymbol j k hx_η hx_ext hξ4
      · have hle : M + 1 ≤ j + k := by omega
        simp [hjk, hle]
    have hcancel : L_sym.coefficient (x, ξ) - (S₁ + S₂) = ContinuousLinearMap.id ℂ ℂ := by
      rw [← sub_sub, hS_sub]
      exact sum_sharpTerm_cancellation_on hγ_ne hp M hx_η hx_ext hξ4
    have hcomp_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ →L[ℂ] ℂ),
        (L₀.coefficient (x, ξ)).comp (∑ i ∈ s, f i) =
          ∑ i ∈ s, (L₀.coefficient (x, ξ)).comp (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [ha, ContinuousLinearMap.comp_add, ih]
    have hHi1 : (innerRemHi1 η₁ η η_ext χ₀ γ q M).coefficient (x, ξ) =
        (L₀.coefficient (x, ξ)).comp S₁ := by
      dsimp only [S₁]
      rw [innerRemHi1, Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp]
      · simp
    have hHi2 : (innerRemHi2 η₁ η χ₀ γ q M).coefficient (x, ξ) =
        (L₀.coefficient (x, ξ)).comp S₂ := by
      dsimp only [S₂]
      rw [innerRemHi2, Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hijk
        · rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp]
        · simp
      · simp
    have h_alg : L₀.coefficient (x, ξ) - (L₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ)) =
        -((L₀.coefficient (x, ξ)).comp (S₁ + S₂)) := by
      calc L₀.coefficient (x, ξ) - (L₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ))
          = (L₀.coefficient (x, ξ)).comp
              (ContinuousLinearMap.id ℂ ℂ - L_sym.coefficient (x, ξ)) := by
            rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
        _ = (L₀.coefficient (x, ξ)).comp (-(S₁ + S₂)) := by
            congr 1; rw [← hcancel]; abel
        _ = -((L₀.coefficient (x, ξ)).comp (S₁ + S₂)) := ContinuousLinearMap.comp_neg _ _
    rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Symbol.coefficient_neg, Symbol.coefficient_add, Pi.neg_apply, Pi.add_apply, hHi1, hHi2,
      ← ContinuousLinearMap.comp_add]
    exact h_alg
  · have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hL₀ : L₀.coefficient (x, ξ) = 0 := by
      simp [L₀, Symbol.coefficient_ofSpatialSchwartz, hη₁]
    have hLin : (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
        (L₀.comp L_sym)).coefficient (x, ξ) = 0 := by
      rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀, ContinuousLinearMap.zero_comp]
    rw [Symbol.coefficient_sub, Pi.sub_apply, hL₀, hLin, sub_zero,
      coefficient_innerRemHi_eq_zero_of_notMem η₁ η η_ext χ₀ γ q M hx ξ]

private lemma exists_innerRem_H0_bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {η₁ η η_ext : 𝓓(Ω, ℝ)}
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
        let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
          (L₀.comp (divSchrodLeftSym η η_ext χ₀ γ q M))
        let hL₀ : L₀.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
        let hLin : L_in.HasCompactSpatialSupport :=
          (hL₀.comp_right (divSchrodLeftSym η η_ext χ₀ γ q M)).inclusion _
        ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
              (L₀ - L_in).quantizeSobolev (hL₀.sub hLin) 0 =
            R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_M‖ ≤ C := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let K_η₁ : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η₁ : CoordinateSpace n → ℝ), η₁.hasCompactSupport.isCompact⟩
  have hK_ext : (K_η₁ : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1} := fun x hx ↦
    hη_sub (subset_tsupport _ (by
      rw [Function.mem_support, interior_subset (hη₁_sub hx)]; exact one_ne_zero))
  obtain ⟨t, C_f, hCf0, hfac⟩ :=
    factor_H0_of_symbol_le_neg_nat (n := n) (d := -(M : ℝ)) M le_rfl K_η₁
  obtain ⟨t_c, C_c, hCc0, hcomp⟩ := exists_seminorm_comp_left_le (m₂ := 0) K_η₁ L₀ [] []
  choose C_sym hCsym0 hCsym using fun α : List (Fin n) ↦
    exists_seminorm_divSchrodLeftSym_le hΩ K_η₁ hK_ext χ₀ hc₀ hG hQ M (η := η) α []
  choose C_hi hChi0 hChi using fun α : List (Fin n) ↦
    exists_seminorm_innerRemHi_le hΩ K_η₁ hK_ext χ₀ hc₀ hG hQ M (η₁ := η₁) (η := η) α
  have hL_in_bd : ∀ α : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_η₁ α []
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
            (L₀.comp (divSchrodLeftSym η η_ext χ₀ γ q M))) ≤ C := fun α ↦ by
    obtain ⟨t_a, C_a, hCa0, ha⟩ := exists_seminorm_comp_left_le (m₂ := 0) K_η₁ L₀ α []
    choose C_sa hCsa0 hCsa using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_divSchrodLeftSym_le hΩ K_η₁ hK_ext χ₀ hc₀ hG hQ M (η := η) p.1 p.2
    refine ⟨C_a * ∑ p ∈ t_a, C_sa p,
      mul_nonneg hCa0 (Finset.sum_nonneg fun p _ ↦ hCsa0 p), fun {γ q} hCN ↦ ?_⟩
    refine (Symbol.seminorm_inclusion_le _ K_η₁ α [] _).trans ?_
    exact (ha _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hCsa p hCN) hCa0)
  choose C_in hCin0 hCin using hL_in_bd
  let R_fac : ℝ := (1 + (5 : ℝ) ^ 2) ^ ((M : ℝ) / 2)
  have hR0 : 0 ≤ R_fac := by positivity
  let C_α : List (Fin n) → ℝ := fun α ↦
    ((Symbol.seminorm K_η₁ α [] L₀ + C_in α + C_hi α) * R_fac) + C_hi α
  have hCα0 : ∀ α, 0 ≤ C_α α := fun α ↦
    add_nonneg (mul_nonneg (add_nonneg (add_nonneg (apply_nonneg _ _) (hCin0 α)) (hChi0 α)) hR0)
      (hChi0 α)
  refine ⟨C_f * ∑ α ∈ t, C_α α,
    mul_nonneg hCf0 (Finset.sum_nonneg fun α _ ↦ hCα0 α), fun {γ q} hCN ↦ ?_⟩
  let L_sym := divSchrodLeftSym η η_ext χ₀ γ q M
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let L_diff := L₀ - L_in
  let L_hi := -(innerRemHi1 η₁ η η_ext χ₀ γ q M + innerRemHi2 η₁ η χ₀ γ q M)
  let L_low : Symbol n ℂ ℂ (-(M : ℝ)) :=
    Symbol.ofBoundedFrequencySupport (L_diff.coefficient - L_hi.coefficient)
      (L_diff.contDiff_coefficient.sub L_hi.contDiff_coefficient) 5
      (fun x ξ hξ ↦ sub_eq_zero.2
        (innerRem_agree_highFreq hη₁_sub hη_sub hη_ext_rng χ₀ hc₀
          (cnBoundsOn_iff.1 hCN).2.1 M x ξ hξ))
  let L_rem : Symbol n ℂ ℂ (-(M : ℝ)) := L_low + L_hi
  have hLrem_supp : ∀ x ∉ K_η₁, ∀ ξ, L_rem.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hL₀_x : L₀.coefficient (x, ξ) = 0 := by
      simp [L₀, Symbol.coefficient_ofSpatialSchwartz, hη₁]
    have hLin_x : L_in.coefficient (x, ξ) = 0 := by
      simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_x]
    have hLhi_x : L_hi.coefficient (x, ξ) = 0 :=
      coefficient_innerRemHi_eq_zero_of_notMem η₁ η η_ext χ₀ γ q M hx ξ
    simp [L_rem, L_low, L_diff, hL₀_x, hLin_x, hLhi_x]
  have hLrem_cs : L_rem.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K_η₁, K_η₁.isCompact, hLrem_supp⟩
  have hL₀_cs : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  have hLin_cs : L_in.HasCompactSpatialSupport := (hL₀_cs.comp_right L_sym).inclusion _
  have hcoeff_eq : L_diff.coefficient = L_rem.coefficient := by
    ext p
    simp [L_rem, L_low]
  obtain ⟨R_M, hRM_eq, hRM_bd⟩ := hfac L_rem hLrem_cs hLrem_supp
  refine ⟨R_M, ?_, ?_⟩
  · rw [inclusion_quantizeSobolev_eq_of_coeff_eq (by norm_num) (by linarith)
      (hL₀_cs.sub hLin_cs) hLrem_cs hcoeff_eq, hRM_eq]
  · refine hRM_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) hCf0)
    refine (map_add_le_add (Symbol.seminorm K_η₁ α []) L_low L_hi).trans
      (add_le_add ?_ (hChi α hCN))
    refine (seminorm_ofBoundedFrequencySupport_sub_le M K_η₁ α L_diff L_hi (by norm_num)
      (fun x ξ hξ ↦
        innerRem_agree_highFreq hη₁_sub hη_sub hη_ext_rng χ₀ hc₀
          (cnBoundsOn_iff.1 hCN).2.1 M x ξ hξ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hR0
    have hdiff_bd : Symbol.seminorm K_η₁ α [] L_diff ≤
        Symbol.seminorm K_η₁ α [] L₀ + C_in α := by
      rw [show L_diff = L₀ + -L_in from sub_eq_add_neg _ _]
      refine (map_add_le_add (Symbol.seminorm K_η₁ α []) L₀ (-L_in)).trans ?_
      rw [map_neg_eq_map]
      dsimp only [L_in, L_sym]
      exact add_le_add le_rfl (hCin α hCN)
    exact add_le_add hdiff_bd (hChi α hCN)

private lemma exists_outerRem_H0_bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {η₁ η η_ext ψ₁ : 𝓓(Ω, ℝ)}
    (hψ₁_sub : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η₁ z = 1})
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
        let L_sym := divSchrodLeftSym η η_ext χ₀ γ q M
        let L_out : Symbol n ℂ ℂ 0 :=
          L_sym - Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
        let hL_sym : L_sym.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
            η.hasCompactSupport.isCompact,
            fun _ hx ξ ↦ coefficient_divSchrodLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q M hx ξ⟩
        let hL₀ : L₀.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
        let hL_out : L_out.HasCompactSpatialSupport :=
          hL_sym.sub ((hL₀.comp_right L_sym).inclusion _)
        ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
              L_out.quantizeSobolev hL_out 0 ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
            R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_M‖ ≤ C := by
  let K_out : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ) \ interior {z | η₁ z = 1},
      η.hasCompactSupport.isCompact.diff isOpen_interior⟩
  let K_ψ₁ : Compacts (CoordinateSpace n) :=
    ⟨tsupport (ψ₁ : CoordinateSpace n → ℝ), ψ₁.hasCompactSupport.isCompact⟩
  have hdisj : Disjoint (K_out : Set (CoordinateSpace n)) (K_ψ₁ : Set (CoordinateSpace n)) := by
    rw [Set.disjoint_left]
    intro x hx_out hx_ψ₁
    exact hx_out.2 (hψ₁_sub hx_ψ₁)
  obtain ⟨δ, hδ, hdist⟩ :=
    exists_dist_le_of_isCompact_disjoint K_out.isCompact K_ψ₁.isCompact hdisj
  have hψ₁_zero : ∀ y ∉ K_ψ₁, testToSchwartzC ψ₁ y = 0 := fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨t, C_disj, hCdisj0, hdisj_bd⟩ := exists_isRightSmoothingH0Op_disjoint_support
    (m := (0 : ℝ)) le_rfl K_out K_ψ₁ hδ hdist (testToSchwartzC ψ₁) hψ₁_zero M
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  have hKout_ext : (K_out : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1} :=
    fun x hx ↦ hη_sub hx.1
  choose C_sym hCsym0 hCsym using fun (α β : List (Fin n)) ↦
    exists_seminorm_divSchrodLeftSym_le hΩ K_out hKout_ext χ₀ hc₀ hG hQ M (η := η) α β
  have hLin_bd : ∀ α : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_out [] α
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
            (L₀.comp (divSchrodLeftSym η η_ext χ₀ γ q M))) ≤ C := fun α ↦ by
    obtain ⟨t_a, C_a, hCa0, ha⟩ := exists_seminorm_comp_left_le (m₂ := 0) K_out L₀ [] α
    refine ⟨C_a * ∑ p ∈ t_a, C_sym p.1 p.2,
      mul_nonneg hCa0 (Finset.sum_nonneg fun p _ ↦ hCsym0 p.1 p.2), fun {γ q} hCN ↦ ?_⟩
    refine (Symbol.seminorm_inclusion_le _ K_out [] α _).trans ?_
    exact (ha _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hCsym p.1 p.2 hCN)
      hCa0)
  choose C_in hCin0 hCin using hLin_bd
  refine ⟨C_disj * ∑ α ∈ t, (C_sym [] α + C_in α),
    mul_nonneg hCdisj0 (Finset.sum_nonneg fun α _ ↦ add_nonneg (hCsym0 [] α) (hCin0 α)),
    fun {γ q} hCN ↦ ?_⟩
  let L_sym := divSchrodLeftSym η η_ext χ₀ γ q M
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let L_out : Symbol n ℂ ℂ 0 := L_sym - L_in
  have hL_sym : L_sym.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
      η.hasCompactSupport.isCompact,
      fun _ hx ξ ↦ coefficient_divSchrodLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q M hx ξ⟩
  have hL₀ : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  have hL_out : L_out.HasCompactSpatialSupport := hL_sym.sub ((hL₀.comp_right L_sym).inclusion _)
  have hLout_supp : ∀ x ∉ K_out, ∀ ξ, L_out.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    by_cases hxη : x ∈ tsupport (η : CoordinateSpace n → ℝ)
    · have hx_int : x ∈ interior {z | η₁ z = 1} := by
        by_contra hnt
        exact hx ⟨hxη, hnt⟩
      have h1 : η₁ x = 1 := interior_subset hx_int
      have hL₀_1 : L₀.coefficient (x, ξ) = ContinuousLinearMap.id ℂ ℂ := by
        simp [L₀, Symbol.coefficient_ofSpatialSchwartz, h1]
      have hLin_eq : L_in.coefficient (x, ξ) = L_sym.coefficient (x, ξ) := by
        simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_1]
      simp [L_out, hLin_eq]
    · have hη₁ : x ∉ tsupport (η₁ : CoordinateSpace n → ℝ) := fun hx₁ ↦
        hxη (subset_tsupport _ (by
          rw [Function.mem_support, interior_subset (hη₁_sub hx₁)]; exact one_ne_zero))
      have h0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hη₁
      have hL₀_0 : L₀.coefficient (x, ξ) = 0 := by
        simp [L₀, Symbol.coefficient_ofSpatialSchwartz, h0]
      have hLin_0 : L_in.coefficient (x, ξ) = 0 := by
        simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_0]
      have hLsym_0 : L_sym.coefficient (x, ξ) = 0 :=
        coefficient_divSchrodLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q M hxη ξ
      simp [L_out, hLsym_0, hLin_0]
  obtain ⟨R_M, hRM_eq, hRM_bd⟩ := hdisj_bd L_out hL_out hLout_supp
  refine ⟨R_M, hRM_eq, hRM_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
    hCdisj0)⟩
  rw [show L_out = L_sym + -L_in from sub_eq_add_neg _ _]
  refine (map_add_le_add (Symbol.seminorm K_out [] α) L_sym (-L_in)).trans ?_
  rw [map_neg_eq_map]
  exact add_le_add (hCsym [] α hCN) (hCin α hCN)

/-- Complexification preserves the operator norm bound `‖extendComplexOp Ω T‖ ≤ ‖T‖`. -/
theorem norm_extendComplexOp_le {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) :
    ‖extendComplexOp Ω T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
  have hsq : ‖extendComplexOp Ω T u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := by
    let f : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := u.toLp
    let fRe : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := Complex.reCLM.compLp f
    let fIm : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := Complex.imCLM.compLp f
    let r₁ : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
      extendZeroLp Ω 2 (T (restrictLp Ω 2 fRe))
    let r₂ : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
      extendZeroLp Ω 2 (T (restrictLp Ω 2 fIm))
    have hl2 : ∀ g : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
        ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := fun g ↦ by
      have hre : (inner ℂ g g).re = ‖g‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]; simp [sq]
      rw [← hre, L2.inner_def]
      change Complex.reCLM (∫ x, inner ℂ (g x) (g x) ∂volume) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (inner ℂ (g x) (g x)).re = ‖g x‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]; simp [sq]
    have hl2R : ∀ g : Lp ℝ 2 (volume : Measure (CoordinateSpace n)),
        ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 := fun g ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
    have hint_R : ∀ g : Lp ℝ 2 (volume : Measure (CoordinateSpace n)),
        Integrable (fun x ↦ (g x) ^ 2) := fun g ↦
      ((Lp.memLp g).integrable_norm_pow two_ne_zero).congr (.of_forall fun x ↦ by simp)
    have hr_sum : ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 = ‖(extendComplexOp Ω T u).toLp‖ ^ 2 := by
      rw [extendComplexOp_toLp]
      change ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 =
        ‖Complex.ofRealCLM.compLp r₁ + Complex.I • Complex.ofRealCLM.compLp r₂‖ ^ 2
      rw [hl2R, hl2R, hl2, ← integral_add (hint_R r₁) (hint_R r₂)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp r₁)
        (Complex.I • Complex.ofRealCLM.compLp r₂), Complex.ofRealCLM.coeFn_compLp r₁,
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp r₂),
        Complex.ofRealCLM.coeFn_compLp r₂] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, Complex.ofRealCLM_apply, smul_eq_mul,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hf_sum : ‖fRe‖ ^ 2 + ‖fIm‖ ^ 2 = ‖f‖ ^ 2 := by
      have hi : ∀ (L : ℂ →L[ℝ] ℝ), Integrable (fun x ↦ (L (f x)) ^ 2) := fun L ↦
        ((Lp.memLp (L.compLp f)).integrable_norm_pow two_ne_zero).congr
          (by filter_upwards [L.coeFn_compLp f] with x hx; simp [hx])
      have hp : ∀ (L : ℂ →L[ℝ] ℝ), ‖L.compLp f‖ ^ 2 = ∫ x, (L (f x)) ^ 2 := fun L ↦ by
        rw [hl2R]
        refine integral_congr_ae ?_
        filter_upwards [L.coeFn_compLp f] with x hx; rw [hx]
      rw [hp Complex.reCLM, hp Complex.imCLM, hl2, ← integral_add (hi _) (hi _)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, sq]
      rw [← Complex.normSq_apply (f x), Complex.normSq_eq_norm_sq, sq]
    have hres : ∀ g : Lp ℝ 2 (volume : Measure (CoordinateSpace n)),
        ‖restrictLp Ω 2 g‖ ^ 2 ≤ ‖g‖ ^ 2 := fun g ↦ by
      have hr : ‖restrictLp Ω 2 g‖ ^ 2 = ∫ x in (Ω : Set (CoordinateSpace n)), (g x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_restrictLp Ω 2 g] with x hx; simp [hx, sq]
      rw [hr, hl2R]
      exact setIntegral_le_integral (hint_R g) (.of_forall fun _ ↦ sq_nonneg _)
    have h1 : ‖r₁‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖fRe‖ ^ 2 := by
      have hle : ‖r₁‖ ≤ ‖T‖ * ‖fRe‖ := by
        rw [show ‖r₁‖ = ‖T (restrictLp Ω 2 fRe)‖ from norm_extendZeroLp Ω 2 _]
        exact (T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (hres fRe)) (norm_nonneg T))
      exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mpr
        hle).trans_eq (mul_pow _ _ _)
    have h2 : ‖r₂‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖fIm‖ ^ 2 := by
      have hle : ‖r₂‖ ≤ ‖T‖ * ‖fIm‖ := by
        rw [show ‖r₂‖ = ‖T (restrictLp Ω 2 fIm)‖ from norm_extendZeroLp Ω 2 _]
        exact (T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (hres fIm)) (norm_nonneg T))
      exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mpr
        hle).trans_eq (mul_pow _ _ _)
    rw [← BesselPotentialSpace.norm_toLp_eq, ← hr_sum]
    calc ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2
        ≤ ‖T‖ ^ 2 * ‖fRe‖ ^ 2 + ‖T‖ ^ 2 * ‖fIm‖ ^ 2 := add_le_add h1 h2
      _ = ‖T‖ ^ 2 * (‖fRe‖ ^ 2 + ‖fIm‖ ^ 2) := by ring
      _ = (‖T‖ * ‖u‖) ^ 2 := by rw [hf_sum, BesselPotentialSpace.norm_toLp_eq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg u))).mp hsq

/-- Deterministic uniform $H^{-M} \to H^0$ remainder factorization and norm bound for
`borelSepParamSymbol` applied to any bounded operator `T : L²(Ω) →L[ℝ] L²(Ω)` satisfying the
interior left-inverse PDE identity for `-∇·(γ_ext ∇) + q_ext`. -/
theorem exists_uniform_divSchrod_leftInverse_remainder_bound {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {η η_ext ψ₁ : 𝓓(Ω, ℝ)}
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (hψ₁_sub : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M : ℕ) :
    let B := coeffBoundTable (n := n) c₀ G Q
    let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
        (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω),
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
          tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) →
          extendComplexOp Ω T
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2
              (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
                (contDiff_smoothExtConductivity γ η_ext)
                (contDiff_smoothExtPotential q η_ext) u hu)) =
            SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) →
        let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
        let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
          (satisfiesBoundTable_evalSOC hΩ hCN)
        ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
          (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
              b.quantizeSobolev hb 0) ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁)) =
            R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_M‖ ≤ ‖T‖ * C₁ + C₂ := by
  intro B hB
  let U : Set (CoordinateSpace n) := interior {z | η z = 1} ∩ (Ω : Set (CoordinateSpace n))
  have hU_open : IsOpen U := isOpen_interior.inter Ω.isOpen
  have hψ₁_U : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ U :=
    Set.subset_inter hψ₁_sub ψ₁.tsupport_subset
  obtain ⟨η₁₀, hη₁_sm, _, hη₁_one, hη₁_supp, hη₁_tsupp⟩ :=
    ψ₁.hasCompactSupport.isCompact.exists_contDiff_cutoff_eventuallyEq_one hU_open hψ₁_U
  let η₁ : 𝓓(Ω, ℝ) := ⟨η₁₀, hη₁_sm, hη₁_supp, hη₁_tsupp.trans Set.inter_subset_right⟩
  have hψ₁_int : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η₁ z = 1} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (hη₁_one x hx)
  have hη₁_int : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1} :=
    hη₁_tsupp.trans Set.inter_subset_left
  obtain ⟨C_in, hCin0, hInner⟩ :=
    exists_innerRem_H0_bound hΩ hη₁_int hη_sub hη_ext_rng χ₀ hc₀ hG hQ M
  obtain ⟨C_out, hCout0, hOuter⟩ :=
    exists_outerRem_H0_bound hΩ hψ₁_int hη₁_int hη_sub χ₀ hc₀ hG hQ M
  let K_η : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ), η.hasCompactSupport.isCompact⟩
  obtain ⟨t_rem, C_rem0, hCrem00, hfac_rem⟩ :=
    factor_H0_of_symbol_le_neg_nat (n := n) (d := -2 - ((M + 1 : ℕ) : ℝ)) M
      (by push_cast; linarith) K_η
  choose C_rem_α hCrem_α0 hCrem_α using fun α : List (Fin n) ↦
    exists_seminorm_borelSepParamRemainder_le η χ₀ χ_b B hB (M + 1) K_η α []
  let M_ψ_neg : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.smulLeftCLM (-(M : ℝ)) (testToSchwartzC ψ₁)
  let C₁ : ℝ := C_in * ‖M_ψ_neg‖ + C_out
  let C₂ : ℝ := (C_rem0 * ∑ α ∈ t_rem, C_rem_α α) * ‖M_ψ_neg‖
  have hC₁0 : 0 ≤ C₁ := add_nonneg (mul_nonneg hCin0 (norm_nonneg _)) hCout0
  have hC₂0 : 0 ≤ C₂ := mul_nonneg (mul_nonneg hCrem00
    (Finset.sum_nonneg fun α _ ↦ hCrem_α0 α)) (norm_nonneg _)
  refine ⟨C₁, C₂, hC₁0, hC₂0, fun {γ q} hCN T hInv ↦ ?_⟩
  dsimp only
  let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
  let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
    (satisfiesBoundTable_evalSOC hΩ hCN)
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let hL₀ : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  let L_sym := divSchrodLeftSym η η_ext χ₀ γ q M
  let hL_sym : L_sym.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
      η.hasCompactSupport.isCompact,
      fun _ hx ξ ↦ coefficient_divSchrodLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q M hx ξ⟩
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let hLin : L_in.HasCompactSpatialSupport := (hL₀.comp_right L_sym).inclusion _
  let L_out : Symbol n ℂ ℂ 0 := L_sym - L_in
  let hL_out : L_out.HasCompactSpatialSupport := hL_sym.sub hLin
  let b_part := sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (M + 1)
  let hb_part : b_part.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_sepParamPartialSum _ η χ₀ (M + 1)
  let b_rem := borelSepParamRemainder η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN) (M + 1)
  have hb_rem_supp : ∀ x ∉ K_η, ∀ ξ, b_rem.coefficient (x, ξ) = 0 := fun x hx ξ ↦
    coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB _ (M + 1) hx ξ
  have hb_rem : b_rem.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K_η, K_η.isCompact, hb_rem_supp⟩
  have hPDE_op :
      extendComplexOp Ω T ∘L
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_sym.quantizeSobolev hL_sym 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_part.quantizeSobolev hb_part 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply,
      smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC ψ₁) v]
    let w := SchwartzMap.smulLeftCLM ℂ (testToSchwartzC ψ₁ : CoordinateSpace n → ℂ) v
    have hw_cs : HasCompactSupport (w : CoordinateSpace n → ℂ) :=
      HasCompactSupport.intro ψ₁.hasCompactSupport.isCompact fun x hx ↦ by
        simp [w, SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC ψ₁).hasTemperateGrowth,
          image_eq_zero_of_notMem_tsupport hx]
    let u := quantizeSchwartz b_part hb_part w
    have hu_cs : HasCompactSupport (u : CoordinateSpace n → ℂ) :=
      hasCompactSupport_quantizeSchwartz b_part hb_part w
    have hu_tsupp : tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) :=
      tsupport_quantizeSchwartz_subset (isClosed_tsupport _) b_part hb_part
        (fun x hx ξ ↦ coefficient_sepParamPartialSum_eq_zero_of_notMem _ η χ₀ (M + 1) hx ξ) hw_cs
    have hRHS : (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_part.quantizeSobolev hb_part 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u :=
      inclusion_quantizeSobolev_toBesselPotentialSpaceCLM_zero _ b_part hb_part w u
        (quantizeSchwartz_apply b_part hb_part w)
    have hLHS_schwartz : ∀ x,
        divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
          (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
          u hu_cs x =
        quantizeSchwartzValue L_sym.coefficient w x := fun x ↦ by
      rw [divSchrodApplySchwartz_quantizeSchwartzValue_eq _ _ b_part hb_part w x,
        quantizeSchwartzValue_def, quantizeSchwartzValue_def]
      congr 2; funext ζ; congr 2
      simp [L_sym, b_part, divSchrodLeftSym, Symbol.coefficient_sum, Symbol.coefficient_inclusion]
    have hLHS : (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          L_sym.quantizeSobolev hL_sym 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
            (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
            u hu_cs) :=
      inclusion_quantizeSobolev_toBesselPotentialSpaceCLM_zero _ L_sym hL_sym w _ hLHS_schwartz
    change extendComplexOp Ω T ((BesselPotentialSpace.inclusion _ ∘L L_sym.quantizeSobolev hL_sym 0)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w)) =
      (BesselPotentialSpace.inclusion _ ∘L b_part.quantizeSobolev hb_part 0)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w)
    rw [hLHS, hRHS]
    exact hInv u hu_cs hu_tsupp
  have hM_η₁_ψ₁ :
      BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η₁) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) :=
    smulLeftCLM_comp_smulLeftCLM_test η₁ ψ₁ fun y ↦ by
      by_cases hy : y ∈ tsupport (ψ₁ : CoordinateSpace n → ℝ)
      · rw [interior_subset (hψ₁_int hy), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hOp_L₀ :
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          L₀.quantizeSobolev hL₀ 0 =
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η₁) :=
    Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_testToSchwartzC η₁) 0
  have hb_split :
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0 =
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_part.quantizeSobolev hb_part 0 +
        BesselPotentialSpace.inclusion (by push_cast; linarith :
            (0 : ℝ) ≤ 0 - (-2 - ((M + 1 : ℕ) : ℝ))) ∘L
          b_rem.quantizeSobolev hb_rem 0 := by
    have hbeq : b = b_part +
        Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg (M + 1))) b_rem :=
      borelSepParamSymbol_eq_add_remainder η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
        (M + 1)
    have hq_eq : b.quantizeSobolev hb 0 =
        b_part.quantizeSobolev hb_part 0 +
          (Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg (M + 1)))
            b_rem).quantizeSobolev (hb_rem.inclusion _) 0 := by
      have hcongr : ∀ {a₁ a₂ : Symbol n ℂ ℂ (-2)} (h : a₁ = a₂)
          (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport),
          a₁.quantizeSobolev ha₁ 0 = a₂.quantizeSobolev ha₂ 0 := fun h _ _ ↦ by subst h; rfl
      rw [hcongr hbeq hb (hb_part.add (hb_rem.inclusion _)),
        Symbol.quantizeSobolev_add hb_part (hb_rem.inclusion _)
          (hb_part.add (hb_rem.inclusion _)) 0]
    rw [hq_eq, ContinuousLinearMap.comp_add]
    congr 1
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply]
    rw [Symbol.quantizeSobolev_inclusion_algebra, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_inclusion]
  obtain ⟨R_in, hRin_eq, hRin_bd⟩ := hInner hCN
  obtain ⟨R_out, hRout_eq, hRout_bd⟩ := hOuter hCN
  obtain ⟨R_rem, hRrem_eq, hRrem_bd⟩ := hfac_rem b_rem hb_rem hb_rem_supp
  let R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    extendComplexOp Ω T ∘L (R_in ∘L M_ψ_neg - R_out) - R_rem ∘L M_ψ_neg
  refine ⟨R_M, ?_, ?_⟩
  · have h_in_diff :
        (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁)) =
          (R_in ∘L M_ψ_neg) ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      have h_in0 : BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            (L₀ - L_in).quantizeSobolev (hL₀.sub hLin) 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) := by
        rw [Symbol.quantizeSobolev_sub hL₀ hLin (hL₀.sub hLin) 0,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.comp_assoc (BesselPotentialSpace.inclusion _), hOp_L₀, hM_η₁_ψ₁]
      rw [h_in0, hRin_eq, ContinuousLinearMap.comp_assoc,
        ← smulLeftCLM_comp_inclusion_order (by linarith : -(M : ℝ) ≤ 0),
        ← ContinuousLinearMap.comp_assoc]
    have h_sym_split :
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_sym.quantizeSobolev hL_sym 0) =
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) +
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_out.quantizeSobolev hL_out 0) := by
      have hsub : L_sym = L_in + L_out := by dsimp only [L_out]; abel
      have hq : L_sym.quantizeSobolev hL_sym 0 =
          L_in.quantizeSobolev hLin 0 + L_out.quantizeSobolev hL_out 0 := by
        have hcongr : ∀ {a₁ a₂ : Symbol n ℂ ℂ 0} (h : a₁ = a₂)
            (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport),
            a₁.quantizeSobolev ha₁ 0 = a₂.quantizeSobolev ha₂ 0 := fun h _ _ ↦ by subst h; rfl
        rw [hcongr hsub hL_sym (hLin.add hL_out),
          Symbol.quantizeSobolev_add hLin hL_out (hLin.add hL_out) 0]
      rw [hq, ContinuousLinearMap.comp_add]
    have h_out_diff :
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          L_out.quantizeSobolev hL_out 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        R_out ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      rw [ContinuousLinearMap.comp_assoc, hRout_eq]
    have h_rem_part :
        (BesselPotentialSpace.inclusion (by push_cast; linarith :
              (0 : ℝ) ≤ 0 - (-2 - ((M + 1 : ℕ) : ℝ))) ∘L
            b_rem.quantizeSobolev hb_rem 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
          (R_rem ∘L M_ψ_neg) ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      rw [hRrem_eq, ContinuousLinearMap.comp_assoc,
        ← smulLeftCLM_comp_inclusion_order (by linarith : -(M : ℝ) ≤ 0),
        ← ContinuousLinearMap.comp_assoc]
    rw [hb_split, ContinuousLinearMap.add_comp, ← sub_sub, ← hPDE_op, h_sym_split,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ← sub_sub (extendComplexOp Ω T ∘L _),
      ← ContinuousLinearMap.comp_sub (extendComplexOp Ω T),
      h_in_diff, h_out_diff, h_rem_part]
    simp only [R_M, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
  · have hT_norm : ‖extendComplexOp Ω T‖ ≤ ‖T‖ := norm_extendComplexOp_le Ω T
    have hRrem_norm : ‖R_rem‖ ≤ C_rem0 * ∑ α ∈ t_rem, C_rem_α α :=
      hRrem_bd.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun α _ ↦ hCrem_α α (satisfiesBoundTable_evalSOC hΩ hCN)) hCrem00)
    calc ‖R_M‖
        ≤ ‖extendComplexOp Ω T ∘L (R_in ∘L M_ψ_neg - R_out)‖ + ‖R_rem ∘L M_ψ_neg‖ :=
          norm_sub_le _ _
      _ ≤ ‖extendComplexOp Ω T‖ * ‖R_in ∘L M_ψ_neg - R_out‖ + ‖R_rem‖ * ‖M_ψ_neg‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖T‖ * (‖R_in‖ * ‖M_ψ_neg‖ + ‖R_out‖) +
            (C_rem0 * ∑ α ∈ t_rem, C_rem_α α) * ‖M_ψ_neg‖ := by
          refine add_le_add (mul_le_mul hT_norm
            ((norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl))
            (norm_nonneg _) (norm_nonneg T))
            (mul_le_mul_of_nonneg_right hRrem_norm (norm_nonneg _))
      _ ≤ ‖T‖ * C₁ + C₂ := by
          dsimp only [C₁, C₂]
          gcongr

end UniformBound

end Papers.arxiv_2605_20004
