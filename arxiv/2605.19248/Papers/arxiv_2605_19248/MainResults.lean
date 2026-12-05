module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19248.Achievability
public import Papers.arxiv_2605_19248.ConverseAndTightness

import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Tight Quantum Oblivious Update Bandwidth Characterizations and Main Results

Combines the CSS achievability protocols (`Achievability.lean`) and the bipartite superdense-coding
converses (`ConverseAndTightness.lean`) to formalize the headline tight characterizations of
Dubey (`arXiv:2605.19248v2`):

1. **Section 6 Tightness Corollary (`cor_tight_alpha_two`, `main.tex` lines 310–312)**:
   unconditional single-symbol tightness `γ_u^q = k * log₂ q = (1 / 2) * γ_u^cl` at `α = 2`.
2. **Section 7 General Tightness (`cor_tight_general`, `\label{cor:tight_general}`)**:
   optimal integer-qudit allocation `β_q = ⌈α / 2⌉` for all `α ≥ 2`, equaling `(1 / 2) * γ_u^cl`
   for even `α` and `((α + 1) / (2 * α)) * γ_u^cl` for odd `α`, plus the asymptotic factor-of-two
   limit (`rem_universal_factor_of_two`, `main.tex` lines 407–409).
3. **Section 1 Main Result (`thm_main_intro`, `thm_main_intro_arrayCode`,
   `thm_main_intro_alpha_two_arrayCode`, `\label{thm:main_intro}`)**: stated both on generator
   families `IsMDSGeneratorFamily` and directly on canonical `TauCeti.IsMDSArrayCode` carriers.
4. **Joint Intended-Domain Non-Vacuity (`nonvacuity_main_results_witness`)**: instantiates the
   headline array-code theorems simultaneously on non-degenerate `(n, k) = (4, 3)` Reed--Solomon
   MDS array codes over `𝔽_7` at `α = 3` and `α = 2`.
-/

namespace Papers.arxiv_2605_19248

open scoped Topology
open Filter

public section

/-- Classical oblivious update bandwidth lower-bound expression `γ_u^cl = α * k * log₂ q`
(`main.tex` line 348). -/
noncomputable def classicalBandwidthBound (α k q : ℕ) : ℝ :=
  (α : ℝ) * (k : ℝ) * Real.logb 2 q

/-- Definitional unfolding of `classicalBandwidthBound`. -/
theorem classicalBandwidthBound_def (α k q : ℕ) :
    classicalBandwidthBound α k q = (α : ℝ) * (k : ℝ) * Real.logb 2 q := by
  rfl

/-- **Section 6 Tightness Corollary (`main.tex` lines 310–312)**: for any `(n, k)` MDS storage code
over `𝔽_q` (`q` prime, `2 ≤ k`, `n ≤ q`) with `α = 2` and stale node `s ∉ Set.range h`, the
single-symbol quantum oblivious update bandwidth is tight at `k * log₂ q = (1 / 2) * γ_u^cl`,
strictly halving the Nakkiran--Shah--Rashmi classical single-symbol lower bound. -/
theorem cor_tight_alpha_two.{u, v, w} {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 2 ≤ k) (hq : n ≤ q)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    (∃ P : QuantumObliviousUpdateProtocol.{0, 0} Γ s h,
        P.CorrectAll ∧ P.CorrectSingleSymbol ∧ (∀ i, Fintype.card (P.H_out i) = q) ∧
          P.dimensionBandwidth = quantumUpdateBandwidth k 1 q) ∧
      (∀ P' : QuantumObliviousUpdateProtocol.{u, v} Γ s h,
        P'.CorrectSingleSymbol → quantumUpdateBandwidth k 1 q ≤ P'.dimensionBandwidth) ∧
      quantumUpdateBandwidth k 1 q = (1 / 2 : ℝ) * classicalBandwidthBound 2 k q ∧
      (∀ P_cl : ClassicalObliviousUpdateProtocol.{w} Γ s h,
        P_cl.CorrectSingleSymbol →
          quantumUpdateBandwidth k 1 q ≤ (1 / 2 : ℝ) * P_cl.bandwidth) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨thm_achievability hMDS hk hq hs,
    fun P' hcorr ↦ (thm_converse hMDS hk1 hs P' hcorr).2.2.2, ?_, fun P_cl hcl ↦ ?_⟩
  · rw [quantumUpdateBandwidth_def, classicalBandwidthBound_def]
    push_cast
    ring
  · have hnsr := (nsr_classical_lower_bound hMDS hk1 hs P_cl hcl).2
    rw [quantumUpdateBandwidth_def]
    push_cast
    linarith

private lemma ceilHalf_cast_of_even {α : ℕ} (heven : Even α) :
    (ceilHalf α : ℝ) = (α : ℝ) / 2 := by
  rcases heven with ⟨m, rfl⟩
  have hm : ceilHalf (m + m) = m := by rw [ceilHalf_def]; omega
  rw [hm, Nat.cast_add]
  ring

private lemma ceilHalf_cast_of_odd {α : ℕ} (hodd : Odd α) :
    (ceilHalf α : ℝ) = ((α : ℝ) + 1) / 2 := by
  rcases hodd with ⟨m, rfl⟩
  have hm : ceilHalf (2 * m + 1) = m + 1 := by rw [ceilHalf_def]; omega
  rw [hm]
  push_cast
  ring

/-- **Corollary `\label{cor:tight_general}` (Tight characterization for all `α ≥ 2`, Section 7,
`main.tex` lines 403–405)**: for any `(n, k)` MDS storage code over `𝔽_q` with `2 ≤ α`, `2 ≤ k`,
update budget `α ≤ 2 * t` (see `README.md#formalization-notes` Item 2), prime `q > ⌈α / 2⌉ * k`, and
stale node
`s ∉ Set.range h`, the optimal integer-qudit bandwidth is `⌈α / 2⌉ * k * log₂ q`, which equals
`(1 / 2) * γ_u^cl` when `α` is even and `((α + 1) / (2 * α)) * γ_u^cl` when `α` is odd. -/
theorem cor_tight_general.{u, v} {q n α k t : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hα : 2 ≤ α) (hk : 2 ≤ k) (ht : α ≤ 2 * t)
    (hq : ceilHalf α * k < q) {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    (∃ P : QuantumObliviousUpdateProtocol.{0, 0} Γ s h,
        P.CorrectAll ∧ P.CorrectBounded t ∧ (∀ i, Fintype.card (P.H_out i) = q ^ ceilHalf α) ∧
          P.dimensionBandwidth = quantumUpdateBandwidth k (ceilHalf α) q) ∧
      (∀ (P' : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (β_i : Fin k → ℕ),
        P'.CorrectBounded t → (∀ i, Fintype.card (P'.H_out i) = q ^ β_i i) →
          (∀ i, ceilHalf α ≤ β_i i) ∧
            quantumUpdateBandwidth k (ceilHalf α) q ≤ P'.dimensionBandwidth) ∧
      (Even α →
        quantumUpdateBandwidth k (ceilHalf α) q = (1 / 2 : ℝ) * classicalBandwidthBound α k q) ∧
      (Odd α →
        quantumUpdateBandwidth k (ceilHalf α) q =
          (((α : ℝ) + 1) / (2 * (α : ℝ))) * classicalBandwidthBound α k q) := by
  obtain ⟨P, hall, -, hcard, hbw, -⟩ := thm_general_achievability hMDS hα hk hq hs
  refine ⟨⟨P, hall, hall.correctBounded t, hcard, hbw⟩, fun P' β_i hcorr hdim ↦ ?_,
    fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · have hconv := (thm_general_converse hMDS (by omega : 1 ≤ α) (by omega : 1 ≤ k)
      ht hs P' hcorr).2.2.2 β_i hdim
    simpa only [ceilHalf_def] using hconv
  · rw [quantumUpdateBandwidth_def, classicalBandwidthBound_def, ceilHalf_cast_of_even heven]
    ring
  · have hα_ne : (α : ℝ) ≠ 0 := by positivity
    rw [quantumUpdateBandwidth_def, classicalBandwidthBound_def, ceilHalf_cast_of_odd hodd]
    field_simp [hα_ne]

/-- **Remark (Universal factor-of-two, `main.tex` lines 407–409)**: the classical-to-quantum
bandwidth factor equals `2` identically for even `α`, and for odd `α = 2 * m + 1` the per-helper
symbol-to-qudit ratio `(2 * m + 1) / ⌈(2 * m + 1) / 2⌉` converges to `2` as `m → ∞`. -/
theorem rem_universal_factor_of_two :
    (∀ α k q : ℕ, Even α →
      classicalBandwidthBound α k q = 2 * quantumUpdateBandwidth k (ceilHalf α) q) ∧
      Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / (ceilHalf (2 * m + 1) : ℝ))
        atTop (𝓝 (2 : ℝ)) := by
  refine ⟨fun α k q heven ↦ ?_, ?_⟩
  · rw [quantumUpdateBandwidth_def, classicalBandwidthBound_def, ceilHalf_cast_of_even heven]
    ring
  · have hrew : (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / (ceilHalf (2 * m + 1) : ℝ)) =
        fun m : ℕ ↦ (2 : ℝ) - 1 / ((m : ℝ) + 1) := by
      funext m
      have hceil : ceilHalf (2 * m + 1) = m + 1 := by rw [ceilHalf_def]; omega
      have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
      rw [hceil]
      push_cast
      field_simp [hpos]
      ring
    rw [hrew]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Theorem `\label{thm:main_intro}` (Main result on generator families, Section 1,
`main.tex` lines 110–116)**: for any `(n, k)` MDS generator family `Γ` over `𝔽_q` with `2 ≤ α`,
`2 ≤ k`, `α ≤ 2 * t` (see `README.md#formalization-notes` Items 1–2), prime `q > ⌈α / 2⌉ * k`, and
stale node
`s ∉ Set.range h`, `⌈α / 2⌉` qudits per helper (`γ_u^q = ⌈α / 2⌉ * k * log₂ q`) is both achievable
for arbitrary updates and optimal among all integer-qudit `t`-bounded protocols. -/
theorem thm_main_intro.{u, v} {q n α k t : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hα : 2 ≤ α) (hk : 2 ≤ k) (ht : α ≤ 2 * t)
    (hq : ceilHalf α * k < q) {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    (∃ P : QuantumObliviousUpdateProtocol.{0, 0} Γ s h,
        P.CorrectAll ∧ P.CorrectBounded t ∧ P.CorrectSingleSymbol ∧
          (∀ i, Fintype.card (P.H_out i) = q ^ ceilHalf α) ∧
          P.dimensionBandwidth = quantumUpdateBandwidth k (ceilHalf α) q) ∧
      (∀ (P' : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (β_i : Fin k → ℕ),
        P'.CorrectBounded t → (∀ i, Fintype.card (P'.H_out i) = q ^ β_i i) →
          (∀ i, ceilHalf α ≤ β_i i) ∧
            quantumUpdateBandwidth k (ceilHalf α) q ≤ P'.dimensionBandwidth) := by
  obtain ⟨⟨P, hall, hbt, hcard, hbw⟩, hconv, -, -⟩ := cor_tight_general hMDS hα hk ht hq hs
  exact ⟨⟨P, hall, hbt, hall.correctSingleSymbol, hcard, hbw⟩, hconv⟩

/-- **Theorem `\label{thm:main_intro}` on canonical `TauCeti.IsMDSArrayCode` carriers**: for any
`(n, k)` MDS linear array code `C : TauCeti.LinearArrayCode (ZMod q) (Fin n) (Fin α)` with `2 ≤ α`,
`2 ≤ k`, `α ≤ 2 * t`, prime `q > ⌈α / 2⌉ * k`, and stale node `s ∉ Set.range h`, the optimal
integer-qudit entanglement-assisted oblivious update bandwidth on `generatorsOfMDSArrayCode hC` is
`quantumUpdateBandwidth k (ceilHalf α) q = ⌈α / 2⌉ * k * log₂ q`. -/
theorem thm_main_intro_arrayCode.{u, v} {q n α k t : ℕ} [Fact (Nat.Prime q)]
    {C : TauCeti.LinearArrayCode (ZMod q) (Fin n) (Fin α)} (hC : TauCeti.IsMDSArrayCode C k)
    (hα : 2 ≤ α) (hk : 2 ≤ k) (ht : α ≤ 2 * t) (hq : ceilHalf α * k < q)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    codeOfGenerators (generatorsOfMDSArrayCode hC) = C ∧
      (∃ P : QuantumObliviousUpdateProtocol.{0, 0} (generatorsOfMDSArrayCode hC) s h,
          P.CorrectAll ∧ P.CorrectBounded t ∧ P.CorrectSingleSymbol ∧
            (∀ i, Fintype.card (P.H_out i) = q ^ ceilHalf α) ∧
            P.dimensionBandwidth = quantumUpdateBandwidth k (ceilHalf α) q) ∧
      (∀ (P' : QuantumObliviousUpdateProtocol.{u, v} (generatorsOfMDSArrayCode hC) s h)
          (β_i : Fin k → ℕ),
        P'.CorrectBounded t → (∀ i, Fintype.card (P'.H_out i) = q ^ β_i i) →
          (∀ i, ceilHalf α ≤ β_i i) ∧
            quantumUpdateBandwidth k (ceilHalf α) q ≤ P'.dimensionBandwidth) := by
  obtain ⟨hcode, hMDS⟩ := isMDSGeneratorFamily_generatorsOfMDSArrayCode hC
  exact ⟨hcode, thm_main_intro hMDS hα hk ht hq hs⟩

/-- **Theorem `\label{thm:main_intro}` (`α = 2` unconditional single-symbol regime on
`TauCeti.IsMDSArrayCode`)**: for any `(n, k)` MDS array code `C` over `𝔽_q` with `α = 2`, `2 ≤ k`,
`n ≤ q`, and `s ∉ Set.range h`, `k * log₂ q` bits-equivalent is achieved with `1` qudit per helper,
is optimal among all single-symbol quantum protocols (even without integer-qudit restrictions), and
is exactly half the Nakkiran--Shah--Rashmi classical single-symbol lower bound. -/
theorem thm_main_intro_alpha_two_arrayCode.{u, v, w} {q n k : ℕ} [Fact (Nat.Prime q)]
    {C : TauCeti.LinearArrayCode (ZMod q) (Fin n) (Fin 2)} (hC : TauCeti.IsMDSArrayCode C k)
    (hk : 2 ≤ k) (hq : n ≤ q) {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h) :
    codeOfGenerators (generatorsOfMDSArrayCode hC) = C ∧
      (∃ P : QuantumObliviousUpdateProtocol.{0, 0} (generatorsOfMDSArrayCode hC) s h,
          P.CorrectAll ∧ P.CorrectSingleSymbol ∧
            (∀ i, Fintype.card (P.H_out i) = q) ∧
            P.dimensionBandwidth = quantumUpdateBandwidth k 1 q) ∧
      (∀ P' : QuantumObliviousUpdateProtocol.{u, v} (generatorsOfMDSArrayCode hC) s h,
        P'.CorrectSingleSymbol → quantumUpdateBandwidth k 1 q ≤ P'.dimensionBandwidth) ∧
      quantumUpdateBandwidth k 1 q = (1 / 2 : ℝ) * classicalBandwidthBound 2 k q ∧
      (∀ P_cl : ClassicalObliviousUpdateProtocol.{w} (generatorsOfMDSArrayCode hC) s h,
        P_cl.CorrectSingleSymbol →
          quantumUpdateBandwidth k 1 q ≤ (1 / 2 : ℝ) * P_cl.bandwidth) := by
  obtain ⟨hcode, hMDS⟩ := isMDSGeneratorFamily_generatorsOfMDSArrayCode hC
  exact ⟨hcode, cor_tight_alpha_two hMDS hk hq hs⟩

/-- **Joint intended-domain non-vacuity witness**: instantiates both `thm_main_intro_arrayCode`
(at `(n, k) = (4, 3)`, `α = 3`, `t = 2`, `q = 7`) and `thm_main_intro_alpha_two_arrayCode`
(at `(n, k) = (4, 3)`, `α = 2`, `q = 7`) on genuine Reed--Solomon `TauCeti.IsMDSArrayCode` spaces
with zero remaining hypotheses. -/
theorem nonvacuity_main_results_witness :
    ∃ (hPrime : Fact (Nat.Prime 7))
      (C₃ : TauCeti.LinearArrayCode (ZMod 7) (Fin 4) (Fin 3))
      (hC₃ : TauCeti.IsMDSArrayCode C₃ 3)
      (C₂ : TauCeti.LinearArrayCode (ZMod 7) (Fin 4) (Fin 2))
      (hC₂ : TauCeti.IsMDSArrayCode C₂ 3),
      (∃ P₃ : QuantumObliviousUpdateProtocol.{0, 0}
          (@generatorsOfMDSArrayCode (ZMod 7) (@ZMod.instField 7 hPrime) 4 3 3 C₃ hC₃)
          3 workedExampleHelpers,
        P₃.CorrectAll ∧ P₃.dimensionBandwidth = quantumUpdateBandwidth 3 2 7) ∧
      (∃ P₂ : QuantumObliviousUpdateProtocol.{0, 0}
          (@generatorsOfMDSArrayCode (ZMod 7) (@ZMod.instField 7 hPrime) 4 2 3 C₂ hC₂)
          3 workedExampleHelpers,
        P₂.CorrectAll ∧ P₂.dimensionBandwidth = quantumUpdateBandwidth 3 1 7 ∧
          quantumUpdateBandwidth 3 1 7 = (1 / 2 : ℝ) * classicalBandwidthBound 2 3 7) := by
  let inst7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpts : Function.Injective (cssEvalPt (q := 7) (n_q := 4)) :=
    injective_cssEvalPt (by decide)
  let Γ₃ : Fin 4 → Matrix (Fin 3) (Fin (3 * 3)) (ZMod 7) :=
    interleavedRSGenerators ⟨cssEvalPt, hpts⟩ 3 3
  let Γ₂ : Fin 4 → Matrix (Fin 2) (Fin (2 * 3)) (ZMod 7) :=
    interleavedRSGenerators ⟨cssEvalPt, hpts⟩ 2 3
  have hMDS₃ : IsMDSGeneratorFamily Γ₃ := isMDSGeneratorFamily_interleavedRS _ 3 (by decide)
  have hMDS₂ : IsMDSGeneratorFamily Γ₂ := isMDSGeneratorFamily_interleavedRS _ 2 (by decide)
  have hC₃ : TauCeti.IsMDSArrayCode (codeOfGenerators Γ₃) 3 :=
    ((isMDSGeneratorFamily_iff_isMDSArrayCode Γ₃).mp hMDS₃).2
  have hC₂ : TauCeti.IsMDSArrayCode (codeOfGenerators Γ₂) 3 :=
    ((isMDSGeneratorFamily_iff_isMDSArrayCode Γ₂).mp hMDS₂).2
  have hq₃ : ceilHalf 3 * 3 < 7 := by rw [ceilHalf_def]; decide
  have hc₃ : ceilHalf 3 = 2 := by rw [ceilHalf_def]
  obtain ⟨-, ⟨P₃, hall₃, -, -, -, hbw₃⟩, -⟩ :=
    @thm_main_intro_arrayCode.{0, 0} 7 4 3 3 2 inst7 (codeOfGenerators Γ₃) hC₃
      (by decide) (by decide) (by decide) hq₃ 3 workedExampleHelpers
      notMem_range_workedExampleHelpers
  rw [hc₃] at hbw₃
  obtain ⟨-, ⟨P₂, hall₂, -, -, hbw₂⟩, -, hhalf, -⟩ :=
    @thm_main_intro_alpha_two_arrayCode.{0, 0, 0} 7 4 3 inst7 (codeOfGenerators Γ₂) hC₂
      (by decide) (by decide) 3 workedExampleHelpers notMem_range_workedExampleHelpers
  exact ⟨inst7, codeOfGenerators Γ₃, hC₃, codeOfGenerators Γ₂, hC₂,
    ⟨P₃, hall₃, hbw₃⟩, ⟨P₂, hall₂, hbw₂, hhalf⟩⟩

end

end Papers.arxiv_2605_19248
