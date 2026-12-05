module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2606_28234.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Temperature Generalized Amplitude Damping Channels (Section 3.1)

Formalizes the zero-temperature bosonic/qudit generalized amplitude damping channel of
Section 3.1 (`sec:genAmpDamp`) of `arXiv:2606.28234`:

- Kraus operators `K_i` (Eq. (7) `eq:genAmpDamp`) and qubit specialization (Eq. (6)).
- Kraus completeness (`∑ K_i† K_i = I`), complete positivity and trace preservation (CPTP).
- Non-unitality (`Λ_γ(I) ≠ I` for `d ≥ 2`, `γ > 0`) and ground-state fixed point `|0⟩⟨0|`.
- Exact semigroup composition `Λ_{γ₁} ∘ Λ_{γ₂} = Λ_{1 - (1 - γ₁)(1 - γ₂)}` and closed-form
  iterates for both single-qudit and `n`-qudit product channels.
- Asymptotic convergence `Λ_γ^[ℓ](ρ) → |0⟩⟨0|` and `(Λ_γ^{⊗ V})^[ℓ](ρ) → |00…0⟩⟨00…0|`.
- Short-time single-loss transition probability `j (1 - γ(t))^{j - 1} γ(t) = j κ t + O(t²)`.

## Main definitions

- `Papers.arxiv_2606_28234.ampDampKraus`, `ampDampChannel`: single-qudit Kraus operators and
  channel map.
- `Papers.arxiv_2606_28234.multiAmpDampKraus`, `multiAmpDampChannel`: `n`-qudit product
  generalized amplitude damping channel.

## Main results

- `Papers.arxiv_2606_28234.sum_conjTranspose_mul_ampDampKraus`,
  `Papers.arxiv_2606_28234.isDensityMatrix_ampDampChannel`.
- `Papers.arxiv_2606_28234.ampDampChannel_nonunital`,
  `Papers.arxiv_2606_28234.ampDampChannel_pureState_zero`.
- `Papers.arxiv_2606_28234.ampDampChannel_comp`,
  `Papers.arxiv_2606_28234.tendsto_ampDampChannel_iterate`,
  `Papers.arxiv_2606_28234.tendsto_multiAmpDampChannel_iterate`.
- `Papers.arxiv_2606_28234.shortTime_singleLoss_isBigO`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Filter Matrix Topology
open scoped ComplexOrder

/-- Kraus operator `K_i` of the `d`-level zero-temperature generalized amplitude damping channel
(Sec. 3.1, Eq. (7) `eq:genAmpDamp`, lines 648–650):
`K_i = ∑_{j=i}^{d-1} √(C(j, i) (1 - γ)^{j-i} γ^i) |j - i⟩⟨j|`. -/
noncomputable def ampDampKraus (d : ℕ) (γ : ℝ) (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    if a.val + i.val = b.val then
      (Real.sqrt ((Nat.choose b.val i.val : ℝ) * (1 - γ) ^ a.val * γ ^ i.val) : ℂ)
    else 0

/-- Entrywise evaluation of `ampDampKraus`. -/
theorem ampDampKraus_apply (d : ℕ) (γ : ℝ) (i a b : Fin d) :
    ampDampKraus d γ i a b =
      if a.val + i.val = b.val then
        (Real.sqrt ((Nat.choose b.val i.val : ℝ) * (1 - γ) ^ a.val * γ ^ i.val) : ℂ)
      else 0 := by
  simp [ampDampKraus]

/-- Qubit specialization (`d = 2`, Eq. (6), lines 620–623):
`K_0 = |0⟩⟨0| + √(1 - p) |1⟩⟨1|` and `K_1 = √p |0⟩⟨1|`. -/
theorem ampDampKraus_two_eq (p : ℝ) :
    ampDampKraus 2 p 0 0 0 = 1 ∧
    ampDampKraus 2 p 0 0 1 = 0 ∧
    ampDampKraus 2 p 0 1 0 = 0 ∧
    ampDampKraus 2 p 0 1 1 = (Real.sqrt (1 - p) : ℂ) ∧
    ampDampKraus 2 p 1 0 0 = 0 ∧
    ampDampKraus 2 p 1 0 1 = (Real.sqrt p : ℂ) ∧
    ampDampKraus 2 p 1 1 0 = 0 ∧
    ampDampKraus 2 p 1 1 1 = 0 := by
  simp [ampDampKraus_apply]

/-- Single-qudit zero-temperature amplitude damping channel
`Λ_γ(ρ) = ∑_{i=0}^{d-1} K_i ρ K_i†` (Sec. 3.1, line 662). -/
noncomputable def ampDampChannel (d : ℕ) (γ : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin d, ampDampKraus d γ i * ρ * (ampDampKraus d γ i)ᴴ

/-- Kraus completeness: `∑_{i=0}^{d-1} K_i† K_i = I` for `0 ≤ γ ≤ 1`. -/
theorem sum_conjTranspose_mul_ampDampKraus (d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∑ i : Fin d, (ampDampKraus d γ i)ᴴ * ampDampKraus d γ i = 1 := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ampDampKraus_apply,
    Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hinner : ∀ i : Fin d,
        (∑ c : Fin d,
          star (if c.val + i.val = a.val then
              (Real.sqrt ((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ c.val * γ ^ i.val) : ℂ)
            else 0) *
          if c.val + i.val = a.val then
            (Real.sqrt ((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ c.val * γ ^ i.val) : ℂ)
          else 0) =
        if i.val ≤ a.val then
          (((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ (a.val - i.val) * γ ^ i.val : ℝ) : ℂ)
        else 0 := by
      intro i
      by_cases hle : i.val ≤ a.val
      · simp only [hle, ↓reduceIte]
        let c₀ : Fin d := ⟨a.val - i.val, lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
        have hterm : ∀ c : Fin d,
            star (if c.val + i.val = a.val then
                (Real.sqrt ((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ c.val * γ ^ i.val) : ℂ)
              else 0) *
            (if c.val + i.val = a.val then
              (Real.sqrt ((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ c.val * γ ^ i.val) : ℂ)
            else 0) =
            if c = c₀ then
              (((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ (a.val - i.val) * γ ^ i.val : ℝ) : ℂ)
            else 0 := by
          intro c
          have hiff : c.val + i.val = a.val ↔ c = c₀ := by
            constructor
            · intro h; ext; dsimp [c₀]; omega
            · intro h; subst h; dsimp [c₀]; omega
          split_ifs with h1' h2' h3'
          · have hc : c.val = a.val - i.val := by omega
            have hnn : 0 ≤ (Nat.choose a.val i.val : ℝ) * (1 - γ) ^ c.val * γ ^ i.val := by
              positivity
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hnn, hc]
          · exact absurd (hiff.mp h1') h2'
          · exact absurd (hiff.mpr h3') h1'
          · simp
        rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
        simp
      · simp only [hle, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : c.val + i.val ≠ a.val := by omega
        simp [hne]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    have hfin :
        (∑ i : Fin d, if i.val ≤ a.val then
            (((Nat.choose a.val i.val : ℝ) * (1 - γ) ^ (a.val - i.val) * γ ^ i.val : ℝ) : ℂ)
          else 0) =
        ((∑ k ∈ Finset.range (a.val + 1),
            γ ^ k * (1 - γ) ^ (a.val - k) * (Nat.choose a.val k : ℝ) : ℝ) : ℂ) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ if k ≤ a.val then
          (((Nat.choose a.val k : ℝ) * (1 - γ) ^ (a.val - k) * γ ^ k : ℝ) : ℂ) else 0) d]
      rw [Complex.ofReal_sum]
      have hsub : Finset.range (a.val + 1) ⊆ Finset.range d :=
        Finset.range_mono (Nat.succ_le_of_lt a.isLt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : k ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hle, ↓reduceIte]
        push_cast
        ring
      · intro k _ hk
        have hgt : ¬ k ≤ a.val := by
          simp only [Finset.mem_range] at hk
          omega
        simp [hgt]
    rw [hfin, ← add_pow γ (1 - γ) a.val]
    have hadd : γ + (1 - γ) = 1 := by ring
    simp [hadd]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : c.val + i.val = a.val
    · have habv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      simp only [hca, habv, ↓reduceIte, mul_zero]
    · simp only [hca, ↓reduceIte, star_zero, zero_mul]

/-- `ampDampChannel` preserves positive semidefiniteness. -/
theorem ampDampChannel_posSemidef (d : ℕ) (γ : ℝ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) :
    (ampDampChannel d γ ρ).PosSemidef := by
  rw [ampDampChannel]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦ by
    simpa [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same (ampDampKraus d γ i)

/-- `ampDampChannel` is trace-preserving for `0 ≤ γ ≤ 1`. -/
theorem trace_ampDampChannel (d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (ampDampChannel d γ ρ).trace = ρ.trace := by
  rw [ampDampChannel, Matrix.trace_sum]
  have hcyc : ∀ i : Fin d,
      (ampDampKraus d γ i * ρ * (ampDampKraus d γ i)ᴴ).trace =
        ((ampDampKraus d γ i)ᴴ * ampDampKraus d γ i * ρ).trace := fun i ↦
    Matrix.trace_mul_cycle _ _ _
  rw [Finset.sum_congr rfl fun i _ ↦ hcyc i, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_conjTranspose_mul_ampDampKraus d h0 h1, Matrix.one_mul]

/-- `ampDampChannel` maps density matrices to density matrices (CPTP, Sec. 3.1). -/
theorem isDensityMatrix_ampDampChannel (d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ampDampChannel d γ ρ) where
  posSemidef := ampDampChannel_posSemidef d γ hρ.posSemidef
  trace_eq_one := by rw [trace_ampDampChannel d h0 h1, hρ.trace_eq_one]

/-- Single-qudit transfer kernel `T_γ(a, b; x, y) = ∑_i (K_i)_{a, x} (K_i†)_{y, b}` encoding
`ampDampChannel d γ ρ a b = ∑ x y, T_γ(a, b; x, y) ρ_{x, y}`. -/
private noncomputable def ampDampTransfer (d : ℕ) (γ : ℝ) (a b x y : Fin d) : ℂ :=
  ∑ i : Fin d, ampDampKraus d γ i a x * star (ampDampKraus d γ i b y)

private lemma ampDampChannel_apply_eq_sum_transfer (d : ℕ) (γ : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    ampDampChannel d γ ρ a b =
      ∑ x : Fin d, ∑ y : Fin d, ampDampTransfer d γ a b x y * ρ x y := by
  simp only [ampDampChannel, ampDampTransfer, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  calc
    ∑ i : Fin d, ∑ y : Fin d, ∑ x : Fin d,
        ampDampKraus d γ i a x * ρ x y * star (ampDampKraus d γ i b y)
        = ∑ i : Fin d, ∑ x : Fin d, ∑ y : Fin d,
            ampDampKraus d γ i a x * ρ x y * star (ampDampKraus d γ i b y) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ x : Fin d, ∑ i : Fin d, ∑ y : Fin d,
          ampDampKraus d γ i a x * ρ x y * star (ampDampKraus d γ i b y) := Finset.sum_comm
    _ = ∑ x : Fin d, ∑ y : Fin d, ∑ i : Fin d,
          ampDampKraus d γ i a x * star (ampDampKraus d γ i b y) * ρ x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ampDampTransfer_eval (d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (a b x y : Fin d) :
    ampDampTransfer d γ a b x y =
      if a ≤ x ∧ b ≤ y ∧ x.val - a.val = y.val - b.val then
        ((Real.sqrt ((Nat.choose x.val (x.val - a.val) : ℝ) *
            (Nat.choose y.val (y.val - b.val) : ℝ)) *
          Real.sqrt ((1 - γ) ^ a.val * (1 - γ) ^ b.val) *
          γ ^ (x.val - a.val) : ℝ) : ℂ)
      else 0 := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  rw [ampDampTransfer]
  split_ifs with hcond
  · rcases hcond with ⟨hax, hby, hdiff⟩
    have hax' : a.val ≤ x.val := hax
    have hby' : b.val ≤ y.val := hby
    let i₀ : Fin d := ⟨x.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
    have hpt : ∀ i : Fin d,
        ampDampKraus d γ i a x * star (ampDampKraus d γ i b y) =
          if i = i₀ then
            ((Real.sqrt ((Nat.choose x.val (x.val - a.val) : ℝ) *
                (Nat.choose y.val (y.val - b.val) : ℝ)) *
              Real.sqrt ((1 - γ) ^ a.val * (1 - γ) ^ b.val) *
              γ ^ (x.val - a.val) : ℝ) : ℂ)
          else 0 := by
      intro i
      rw [ampDampKraus_apply, ampDampKraus_apply]
      by_cases hi : i = i₀
      · subst hi
        have h1' : a.val + i₀.val = x.val := by dsimp [i₀]; omega
        have h2' : b.val + i₀.val = y.val := by dsimp [i₀]; omega
        simp only [h1', h2', ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        have hnn1 : 0 ≤ (Nat.choose x.val i₀.val : ℝ) * (1 - γ) ^ a.val * γ ^ i₀.val := by
          positivity
        rw [← Real.sqrt_mul hnn1]
        have heq :
            ((Nat.choose x.val i₀.val : ℝ) * (1 - γ) ^ a.val * γ ^ i₀.val) *
              ((Nat.choose y.val i₀.val : ℝ) * (1 - γ) ^ b.val * γ ^ i₀.val) =
            ((Nat.choose x.val (x.val - a.val) : ℝ) * (Nat.choose y.val (y.val - b.val) : ℝ)) *
              ((1 - γ) ^ a.val * (1 - γ) ^ b.val) *
              (γ ^ (x.val - a.val) * γ ^ (x.val - a.val)) := by
          dsimp [i₀]
          rw [← hdiff]
          ring
        rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul_self (by positivity)]
      · simp only [hi, ↓reduceIte]
        have hnot : ¬ (a.val + i.val = x.val ∧ b.val + i.val = y.val) := by
          rintro ⟨h1', _⟩
          apply hi
          ext
          dsimp [i₀]
          omega
        by_cases h1' : a.val + i.val = x.val
        · have h2' : b.val + i.val ≠ y.val := fun h2' ↦ hnot ⟨h1', h2'⟩
          simp [h1', h2']
        · simp [h1']
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ampDampKraus_apply, ampDampKraus_apply]
    by_cases h1' : a.val + i.val = x.val
    · have h2' : b.val + i.val ≠ y.val := fun h2' ↦
        hcond ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega), by omega⟩
      simp [h1', h2']
    · simp [h1']

/-- Ground-state fixed point: `Λ_γ(|0⟩⟨0|) = |0⟩⟨0|` (Sec. 3.1, line 657). -/
theorem ampDampChannel_pureState_zero (d : ℕ) [NeZero d] {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ampDampChannel d γ (pureState (ket (0 : Fin d))) = pureState (ket (0 : Fin d)) := by
  ext a b
  rw [ampDampChannel_apply_eq_sum_transfer]
  have hpure : ∀ x y : Fin d,
      pureState (ket (0 : Fin d)) x y = if x = 0 ∧ y = 0 then 1 else 0 := by
    intro x y
    rw [pureState_apply, ket_apply, ket_apply]
    split_ifs <;> simp_all
  simp_rw [hpure]
  have hsum :
      (∑ x : Fin d, ∑ y : Fin d,
        ampDampTransfer d γ a b x y * if x = 0 ∧ y = 0 then 1 else 0) =
      ampDampTransfer d γ a b 0 0 := by
    have hinner : ∀ x : Fin d,
        (∑ y : Fin d, ampDampTransfer d γ a b x y * if x = 0 ∧ y = 0 then 1 else 0) =
          if x = 0 then ampDampTransfer d γ a b 0 0 else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
    simp
  rw [hsum, ampDampTransfer_eval d h0 h1]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp
  · have hnot : ¬ (a ≤ (0 : Fin d) ∧ b ≤ (0 : Fin d) ∧
        (0 : Fin d).val - a.val = (0 : Fin d).val - b.val) := by
      rintro ⟨ha, hb, _⟩
      have ha' : a.val ≤ 0 := ha
      have hb' : b.val ≤ 0 := hb
      exact hab ⟨Fin.ext (Nat.eq_zero_of_le_zero ha'), Fin.ext (Nat.eq_zero_of_le_zero hb')⟩
    simp only [hab, hnot, ↓reduceIte]

/-- Non-unitality of the zero-temperature amplitude damping channel (Sec. 3.1, line 656):
for `d ≥ 2` and `0 < γ ≤ 1`, `Λ_γ(I) ≠ I`. -/
theorem ampDampChannel_nonunital {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hpos : 0 < γ) (h1 : γ ≤ 1) :
    ampDampChannel d γ 1 ≠ 1 := by
  intro heq
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have h00 : ampDampChannel d γ 1 z z = (1 : Matrix (Fin d) (Fin d) ℂ) z z :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M z z) heq
  rw [ampDampChannel_apply_eq_sum_transfer] at h00
  have hdiag :
      (∑ x : Fin d, ∑ y : Fin d, ampDampTransfer d γ z z x y * (1 : Matrix (Fin d) (Fin d) ℂ) x y) =
      ∑ x : Fin d, ((γ ^ x.val : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner :
        (∑ y : Fin d, ampDampTransfer d γ z z x y * (1 : Matrix (Fin d) (Fin d) ℂ) x y) =
          ampDampTransfer d γ z z x x := by
      have hpt : ∀ y : Fin d,
          ampDampTransfer d γ z z x y * (1 : Matrix (Fin d) (Fin d) ℂ) x y =
            if y = x then ampDampTransfer d γ z z x x else 0 := by
        intro y
        rw [Matrix.one_apply]
        by_cases h : y = x
        · subst h; simp
        · have h' : x ≠ y := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl fun y _ ↦ hpt y]
      simp
    rw [hinner, ampDampTransfer_eval d hpos.le h1]
    have hzle : z ≤ x := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    simp only [z, hzle, Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one,
      Real.sqrt_one, pow_zero, one_mul, and_self, ↓reduceIte]
  rw [hdiag, Matrix.one_apply_eq, ← Complex.ofReal_sum] at h00
  have hre : (∑ x : Fin d, γ ^ x.val) = 1 := by
    exact_mod_cast h00
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
  have hge : γ ^ z.val + γ ^ o.val ≤ ∑ x : Fin d, γ ^ x.val := by
    have hsub : ({z, o} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ pow_nonneg hpos.le x.val
    simpa [Finset.sum_pair hzo] using hle
  have hval : γ ^ z.val + γ ^ o.val = 1 + γ := by simp [z, o]
  linarith

private lemma choose_mul_choose_step (a i₁ i₂ : ℕ) :
    Nat.choose (a + i₁) i₁ * Nat.choose (a + i₁ + i₂) i₂ =
      Nat.choose (a + (i₁ + i₂)) (i₁ + i₂) * Nat.choose (i₁ + i₂) i₁ := by
  have h1 : Nat.choose (a + i₁) i₁ * (i₁.factorial * a.factorial) = (a + i₁).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i₁ a)
    simpa [Nat.add_sub_cancel, mul_assoc] using this
  have h2 : Nat.choose (a + i₁ + i₂) i₂ * (i₂.factorial * (a + i₁).factorial) =
      (a + i₁ + i₂).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i₂ (a + i₁))
    simpa [Nat.add_sub_cancel, mul_assoc] using this
  have h3 : Nat.choose (a + (i₁ + i₂)) (i₁ + i₂) * ((i₁ + i₂).factorial * a.factorial) =
      (a + (i₁ + i₂)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (i₁ + i₂) a)
    simpa [Nat.add_sub_cancel, mul_assoc] using this
  have h4 : Nat.choose (i₁ + i₂) i₁ * (i₁.factorial * i₂.factorial) = (i₁ + i₂).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i₁ i₂)
    simpa [Nat.add_sub_cancel_left, mul_assoc] using this
  have hfac_ne : a.factorial * i₁.factorial * i₂.factorial * (a + i₁).factorial *
      (i₁ + i₂).factorial ≠ 0 := by positivity
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
  have hlhs :
      Nat.choose (a + i₁) i₁ * Nat.choose (a + i₁ + i₂) i₂ *
        (a.factorial * i₁.factorial * i₂.factorial * (a + i₁).factorial * (i₁ + i₂).factorial) =
      (a + i₁).factorial * (a + i₁ + i₂).factorial * (i₁ + i₂).factorial := by
    calc
      Nat.choose (a + i₁) i₁ * Nat.choose (a + i₁ + i₂) i₂ *
          (a.factorial * i₁.factorial * i₂.factorial * (a + i₁).factorial * (i₁ + i₂).factorial)
          = (Nat.choose (a + i₁) i₁ * (i₁.factorial * a.factorial)) *
              (Nat.choose (a + i₁ + i₂) i₂ * (i₂.factorial * (a + i₁).factorial)) *
              (i₁ + i₂).factorial := by ring
      _ = (a + i₁).factorial * (a + i₁ + i₂).factorial * (i₁ + i₂).factorial := by rw [h1, h2]
  have hrhs :
      Nat.choose (a + (i₁ + i₂)) (i₁ + i₂) * Nat.choose (i₁ + i₂) i₁ *
        (a.factorial * i₁.factorial * i₂.factorial * (a + i₁).factorial * (i₁ + i₂).factorial) =
      (a + i₁).factorial * (a + i₁ + i₂).factorial * (i₁ + i₂).factorial := by
    calc
      Nat.choose (a + (i₁ + i₂)) (i₁ + i₂) * Nat.choose (i₁ + i₂) i₁ *
          (a.factorial * i₁.factorial * i₂.factorial * (a + i₁).factorial * (i₁ + i₂).factorial)
          = (Nat.choose (a + (i₁ + i₂)) (i₁ + i₂) * ((i₁ + i₂).factorial * a.factorial)) *
              (Nat.choose (i₁ + i₂) i₁ * (i₁.factorial * i₂.factorial)) *
              (a + i₁).factorial := by ring
      _ = (a + (i₁ + i₂)).factorial * (i₁ + i₂).factorial * (a + i₁).factorial := by rw [h3, h4]
      _ = (a + i₁).factorial * (a + i₁ + i₂).factorial * (i₁ + i₂).factorial := by
            rw [Nat.add_assoc]; ring
  rw [hlhs, hrhs]

/-- Exact 1-qudit transfer-kernel semigroup composition law. -/
private lemma sum_ampDampTransfer_mul (d : ℕ) {γ₁ γ₂ : ℝ}
    (h10 : 0 ≤ γ₁) (h11 : γ₁ ≤ 1) (h20 : 0 ≤ γ₂) (h21 : γ₂ ≤ 1)
    (a b x y : Fin d) :
    (∑ u : Fin d, ∑ w : Fin d,
        ampDampTransfer d γ₁ a b u w * ampDampTransfer d γ₂ u w x y) =
      ampDampTransfer d (1 - (1 - γ₁) * (1 - γ₂)) a b x y := by
  have h1γ1 : 0 ≤ 1 - γ₁ := sub_nonneg.mpr h11
  have h1γ2 : 0 ≤ 1 - γ₂ := sub_nonneg.mpr h21
  have hprod0 : 0 ≤ (1 - γ₁) * (1 - γ₂) := mul_nonneg h1γ1 h1γ2
  have hprod1 : (1 - γ₁) * (1 - γ₂) ≤ 1 := by nlinarith
  have hγ30 : 0 ≤ 1 - (1 - γ₁) * (1 - γ₂) := by linarith
  have hγ31 : 1 - (1 - γ₁) * (1 - γ₂) ≤ 1 := by linarith
  rw [ampDampTransfer_eval d hγ30 hγ31]
  split_ifs with hcond
  · rcases hcond with ⟨hax, hby, hdiff⟩
    have hax' : a.val ≤ x.val := hax
    have hby' : b.val ≤ y.val := hby
    let k := x.val - a.val
    have hxk : a.val + k = x.val := by omega
    have hyk : b.val + k = y.val := by omega
    have hinner : ∀ u : Fin d,
        (∑ w : Fin d, ampDampTransfer d γ₁ a b u w * ampDampTransfer d γ₂ u w x y) =
          if a ≤ u ∧ u ≤ x then
            ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
              Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
              ((Nat.choose k (u.val - a.val) : ℝ) *
                (γ₁ * (1 - γ₂)) ^ (u.val - a.val) * γ₂ ^ (x.val - u.val)) : ℝ) : ℂ)
          else 0 := by
      intro u
      split_ifs with hu
      · have hau' : a.val ≤ u.val := hu.1
        have hux' : u.val ≤ x.val := hu.2
        let i₁ := u.val - a.val
        let i₂ := x.val - u.val
        have hi₁₂ : i₁ + i₂ = k := by omega
        have hwlt : b.val + i₁ < d := by omega
        let w₀ : Fin d := ⟨b.val + i₁, hwlt⟩
        have hpt : ∀ w : Fin d,
            ampDampTransfer d γ₁ a b u w * ampDampTransfer d γ₂ u w x y =
              if w = w₀ then
                ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                  Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                  ((Nat.choose k i₁ : ℝ) * (γ₁ * (1 - γ₂)) ^ i₁ * γ₂ ^ i₂) : ℝ) : ℂ)
              else 0 := by
          intro w
          rw [ampDampTransfer_eval d h10 h11, ampDampTransfer_eval d h20 h21]
          by_cases hw : w = w₀
          · subst hw
            have hc1 : a ≤ u ∧ b ≤ w₀ ∧ u.val - a.val = w₀.val - b.val :=
              ⟨hu.1, Fin.le_iff_val_le_val.mpr (by dsimp [w₀]; omega), by dsimp [w₀, i₁]; omega⟩
            have hc2 : u ≤ x ∧ w₀ ≤ y ∧ x.val - u.val = y.val - w₀.val :=
              ⟨hu.2, Fin.le_iff_val_le_val.mpr (by dsimp [w₀, i₁]; omega), by dsimp [w₀, i₁]; omega⟩
            simp only [↓reduceIte]
            split_ifs
            rw [← Complex.ofReal_mul]
            congr 1
            have hu_eq : u.val = a.val + i₁ := by dsimp [i₁]; omega
            have hw_eq : w₀.val = b.val + i₁ := rfl
            have hx_eq : x.val = a.val + i₁ + i₂ := by dsimp [i₁, i₂]; omega
            have hy_eq : y.val = b.val + i₁ + i₂ := by dsimp [i₁, i₂]; omega
            have hbx : Nat.choose u.val i₁ * Nat.choose x.val i₂ =
                Nat.choose x.val k * Nat.choose k i₁ := by
              have hstep := choose_mul_choose_step a.val i₁ i₂
              rw [← hx_eq, ← hu_eq, hi₁₂, hxk] at hstep
              exact hstep
            have hby'' : Nat.choose w₀.val i₁ * Nat.choose y.val i₂ =
                Nat.choose y.val k * Nat.choose k i₁ := by
              have hstep := choose_mul_choose_step b.val i₁ i₂
              rw [← hy_eq, ← hw_eq, hi₁₂, hyk] at hstep
              exact hstep
            have hch :
                Real.sqrt ((Nat.choose u.val (u.val - a.val) : ℝ) *
                    (Nat.choose w₀.val (w₀.val - b.val) : ℝ)) *
                  Real.sqrt ((Nat.choose x.val (x.val - u.val) : ℝ) *
                    (Nat.choose y.val (y.val - w₀.val) : ℝ)) =
                Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                  (Nat.choose k i₁ : ℝ) := by
              have hsub1 : u.val - a.val = i₁ := rfl
              have hsub2 : w₀.val - b.val = i₁ := by dsimp [w₀]; omega
              have hsub3 : x.val - u.val = i₂ := rfl
              have hsub4 : y.val - w₀.val = i₂ := by dsimp [w₀, i₁, i₂]; omega
              rw [hsub1, hsub2, hsub3, hsub4, ← Real.sqrt_mul (by positivity)]
              have hprod :
                  ((Nat.choose u.val i₁ : ℝ) * (Nat.choose w₀.val i₁ : ℝ)) *
                    ((Nat.choose x.val i₂ : ℝ) * (Nat.choose y.val i₂ : ℝ)) =
                  ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                    ((Nat.choose k i₁ : ℝ) * (Nat.choose k i₁ : ℝ)) := by
                have hbxR : (Nat.choose u.val i₁ : ℝ) * (Nat.choose x.val i₂ : ℝ) =
                    (Nat.choose x.val k : ℝ) * (Nat.choose k i₁ : ℝ) := by exact_mod_cast hbx
                have hbyR : (Nat.choose w₀.val i₁ : ℝ) * (Nat.choose y.val i₂ : ℝ) =
                    (Nat.choose y.val k : ℝ) * (Nat.choose k i₁ : ℝ) := by exact_mod_cast hby''
                calc
                  ((Nat.choose u.val i₁ : ℝ) * (Nat.choose w₀.val i₁ : ℝ)) *
                      ((Nat.choose x.val i₂ : ℝ) * (Nat.choose y.val i₂ : ℝ))
                      = ((Nat.choose u.val i₁ : ℝ) * (Nat.choose x.val i₂ : ℝ)) *
                          ((Nat.choose w₀.val i₁ : ℝ) * (Nat.choose y.val i₂ : ℝ)) := by ring
                  _ = ((Nat.choose x.val k : ℝ) * (Nat.choose k i₁ : ℝ)) *
                        ((Nat.choose y.val k : ℝ) * (Nat.choose k i₁ : ℝ)) := by rw [hbxR, hbyR]
                  _ = ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                        ((Nat.choose k i₁ : ℝ) * (Nat.choose k i₁ : ℝ)) := by ring
              rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
            have hpow :
                Real.sqrt ((1 - γ₁) ^ a.val * (1 - γ₁) ^ b.val) *
                  Real.sqrt ((1 - γ₂) ^ u.val * (1 - γ₂) ^ w₀.val) =
                Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                  (1 - γ₂) ^ i₁ := by
              rw [← Real.sqrt_mul (by positivity), hu_eq, hw_eq, pow_add, pow_add]
              have hre :
                  ((1 - γ₁) ^ a.val * (1 - γ₁) ^ b.val) *
                    (((1 - γ₂) ^ a.val * (1 - γ₂) ^ i₁) * ((1 - γ₂) ^ b.val * (1 - γ₂) ^ i₁)) =
                  (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                    ((1 - γ₂) ^ i₁ * (1 - γ₂) ^ i₁) := by
                rw [mul_pow, mul_pow]
                ring
              rw [hre, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
            have hγ : γ₁ ^ (u.val - a.val) * γ₂ ^ (x.val - u.val) * (1 - γ₂) ^ i₁ =
                (γ₁ * (1 - γ₂)) ^ i₁ * γ₂ ^ i₂ := by
              change γ₁ ^ i₁ * γ₂ ^ i₂ * (1 - γ₂) ^ i₁ = (γ₁ * (1 - γ₂)) ^ i₁ * γ₂ ^ i₂
              rw [mul_pow]
              ring
            calc
              (Real.sqrt ((Nat.choose u.val (u.val - a.val) : ℝ) *
                    (Nat.choose w₀.val (w₀.val - b.val) : ℝ)) *
                  Real.sqrt ((1 - γ₁) ^ a.val * (1 - γ₁) ^ b.val) * γ₁ ^ (u.val - a.val)) *
                (Real.sqrt ((Nat.choose x.val (x.val - u.val) : ℝ) *
                    (Nat.choose y.val (y.val - w₀.val) : ℝ)) *
                  Real.sqrt ((1 - γ₂) ^ u.val * (1 - γ₂) ^ w₀.val) * γ₂ ^ (x.val - u.val))
                  = (Real.sqrt ((Nat.choose u.val (u.val - a.val) : ℝ) *
                        (Nat.choose w₀.val (w₀.val - b.val) : ℝ)) *
                      Real.sqrt ((Nat.choose x.val (x.val - u.val) : ℝ) *
                        (Nat.choose y.val (y.val - w₀.val) : ℝ))) *
                    (Real.sqrt ((1 - γ₁) ^ a.val * (1 - γ₁) ^ b.val) *
                      Real.sqrt ((1 - γ₂) ^ u.val * (1 - γ₂) ^ w₀.val)) *
                    (γ₁ ^ (u.val - a.val) * γ₂ ^ (x.val - u.val)) := by ring
              _ = (Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                      (Nat.choose k i₁ : ℝ)) *
                    (Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val *
                        ((1 - γ₁) * (1 - γ₂)) ^ b.val) * (1 - γ₂) ^ i₁) *
                    (γ₁ ^ (u.val - a.val) * γ₂ ^ (x.val - u.val)) := by rw [hch, hpow]
              _ = Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                    Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                    ((Nat.choose k i₁ : ℝ) *
                      (γ₁ ^ (u.val - a.val) * γ₂ ^ (x.val - u.val) * (1 - γ₂) ^ i₁)) := by ring
              _ = Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                    Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                    ((Nat.choose k i₁ : ℝ) * (γ₁ * (1 - γ₂)) ^ i₁ * γ₂ ^ i₂) := by rw [hγ]; ring
          · have hnot : ¬ (a ≤ u ∧ b ≤ w ∧ u.val - a.val = w.val - b.val) := by
              rintro ⟨_, hbw, hdw⟩
              have hbw' : b.val ≤ w.val := hbw
              apply hw
              ext
              dsimp [w₀, i₁]
              omega
            simp only [hw, hnot, ↓reduceIte, zero_mul]
        rw [Finset.sum_congr rfl fun w _ ↦ hpt w]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      · refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [ampDampTransfer_eval d h10 h11, ampDampTransfer_eval d h20 h21]
        by_cases h1' : a ≤ u
        · have h2' : ¬ u ≤ x := fun h ↦ hu ⟨h1', h⟩
          simp only [h2', false_and, ↓reduceIte, mul_zero]
        · simp only [h1', false_and, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
    have hsumu :
        (∑ u : Fin d, if a ≤ u ∧ u ≤ x then
            ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
              Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
              ((Nat.choose k (u.val - a.val) : ℝ) *
                (γ₁ * (1 - γ₂)) ^ (u.val - a.val) * γ₂ ^ (x.val - u.val)) : ℝ) : ℂ)
          else 0) =
        ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
          Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
          (∑ j ∈ Finset.range (k + 1),
            (γ₁ * (1 - γ₂)) ^ j * γ₂ ^ (k - j) * (Nat.choose k j : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      have hbij :
          ∑ j ∈ Finset.range (k + 1),
              ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val *
                  ((1 - γ₁) * (1 - γ₂)) ^ b.val) : ℝ) : ℂ) *
                (((γ₁ * (1 - γ₂)) ^ j * γ₂ ^ (k - j) * (Nat.choose k j : ℝ) : ℝ) : ℂ) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin d ↦ a ≤ u ∧ u ≤ x),
              ((Real.sqrt ((Nat.choose x.val k : ℝ) * (Nat.choose y.val k : ℝ)) *
                Real.sqrt (((1 - γ₁) * (1 - γ₂)) ^ a.val * ((1 - γ₁) * (1 - γ₂)) ^ b.val) *
                ((Nat.choose k (u.val - a.val) : ℝ) *
                  (γ₁ * (1 - γ₂)) ^ (u.val - a.val) * γ₂ ^ (x.val - u.val)) : ℝ) : ℂ) := by
        refine Finset.sum_bij (fun j hj ↦
            ⟨a.val + j, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
          omega
        · intro j₁ _ j₂ _ h
          have hv : a.val + j₁ = a.val + j₂ := congrArg Fin.val h
          omega
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hau' : a.val ≤ u.val := hu.1
          have hux' : u.val ≤ x.val := hu.2
          refine ⟨u.val - a.val, Finset.mem_range.mpr (by omega), ?_⟩
          ext; dsimp; omega
        · intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1s : a.val + j - a.val = j := Nat.add_sub_cancel_left _ _
          have h2s : x.val - (a.val + j) = k - j := by omega
          simp only [h1s, h2s, ← Complex.ofReal_mul]
          congr 1
          ring
      rw [hbij, Finset.sum_filter]
    rw [hsumu, ← add_pow (γ₁ * (1 - γ₂)) γ₂ k]
    have hcomb : γ₁ * (1 - γ₂) + γ₂ = 1 - (1 - γ₁) * (1 - γ₂) := by ring
    have hsub1 : 1 - (1 - (1 - γ₁) * (1 - γ₂)) = (1 - γ₁) * (1 - γ₂) := by ring
    rw [hcomb, hsub1, ← hdiff]
  · refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    rw [ampDampTransfer_eval d h10 h11, ampDampTransfer_eval d h20 h21]
    by_cases hc1 : a ≤ u ∧ b ≤ w ∧ u.val - a.val = w.val - b.val
    · have hc2 : ¬ (u ≤ x ∧ w ≤ y ∧ x.val - u.val = y.val - w.val) := by
        rintro ⟨hux, hwy, hd2⟩
        have h1' : a.val ≤ u.val := hc1.1
        have h2' : b.val ≤ w.val := hc1.2.1
        have h3' : u.val ≤ x.val := hux
        have h4' : w.val ≤ y.val := hwy
        exact hcond ⟨le_trans hc1.1 hux, le_trans hc1.2.1 hwy, by omega⟩
      simp only [hc2, ↓reduceIte, mul_zero]
    · simp only [hc1, ↓reduceIte, zero_mul]

/-- Exact semigroup composition law for the zero-temperature amplitude damping channel:
`Λ_{γ₁}(Λ_{γ₂}(ρ)) = Λ_{1 - (1 - γ₁)(1 - γ₂)}(ρ)`. -/
theorem ampDampChannel_comp (d : ℕ) {γ₁ γ₂ : ℝ}
    (h10 : 0 ≤ γ₁) (h11 : γ₁ ≤ 1) (h20 : 0 ≤ γ₂) (h21 : γ₂ ≤ 1)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ampDampChannel d γ₁ (ampDampChannel d γ₂ ρ) =
      ampDampChannel d (1 - (1 - γ₁) * (1 - γ₂)) ρ := by
  ext a b
  rw [ampDampChannel_apply_eq_sum_transfer, ampDampChannel_apply_eq_sum_transfer]
  simp_rw [ampDampChannel_apply_eq_sum_transfer]
  have hre :
      (∑ u : Fin d, ∑ w : Fin d,
        ampDampTransfer d γ₁ a b u w *
          ∑ x : Fin d, ∑ y : Fin d, ampDampTransfer d γ₂ u w x y * ρ x y) =
      ∑ x : Fin d, ∑ y : Fin d,
        (∑ u : Fin d, ∑ w : Fin d,
          ampDampTransfer d γ₁ a b u w * ampDampTransfer d γ₂ u w x y) * ρ x y := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ u : Fin d, ∑ w : Fin d, ∑ x : Fin d, ∑ y : Fin d,
          ampDampTransfer d γ₁ a b u w * (ampDampTransfer d γ₂ u w x y * ρ x y)
          = ∑ u : Fin d, ∑ x : Fin d, ∑ w : Fin d, ∑ y : Fin d,
              ampDampTransfer d γ₁ a b u w * (ampDampTransfer d γ₂ u w x y * ρ x y) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ x : Fin d, ∑ u : Fin d, ∑ w : Fin d, ∑ y : Fin d,
            ampDampTransfer d γ₁ a b u w * (ampDampTransfer d γ₂ u w x y * ρ x y) :=
            Finset.sum_comm
      _ = ∑ x : Fin d, ∑ u : Fin d, ∑ y : Fin d, ∑ w : Fin d,
            ampDampTransfer d γ₁ a b u w * (ampDampTransfer d γ₂ u w x y * ρ x y) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ x : Fin d, ∑ y : Fin d, ∑ u : Fin d, ∑ w : Fin d,
            ampDampTransfer d γ₁ a b u w * ampDampTransfer d γ₂ u w x y * ρ x y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hre]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sum_ampDampTransfer_mul d h10 h11 h20 h21]

/-- `ampDampChannel d 0` is the identity channel. -/
theorem ampDampChannel_zero (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ampDampChannel d 0 ρ = ρ := by
  ext a b
  rw [ampDampChannel_apply_eq_sum_transfer]
  have h1q : ∀ x y : Fin d, ampDampTransfer d 0 a b x y = if x = a ∧ y = b then 1 else 0 := by
    intro x y
    rw [ampDampTransfer_eval d le_rfl zero_le_one]
    by_cases h : x = a ∧ y = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      split_ifs with hc
      · have hax' : a.val ≤ x.val := hc.1
        have hby' : b.val ≤ y.val := hc.2.1
        have hpos : x.val - a.val ≠ 0 := by
          intro h0
          exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        simp only [zero_pow hpos, mul_zero, Complex.ofReal_zero]
      · rfl
  simp_rw [h1q]
  have hinner : ∀ x : Fin d,
      (∑ y : Fin d, (if x = a ∧ y = b then (1 : ℂ) else 0) * ρ x y) =
        if x = a then ρ a b else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
  simp

/-- Closed-form iteration of the zero-temperature amplitude damping channel:
`Λ_γ^[ℓ](ρ) = Λ_{1 - (1 - γ)^ℓ}(ρ)`. -/
theorem ampDampChannel_iterate (d : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ℓ : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (ampDampChannel d γ)^[ℓ] ρ = ampDampChannel d (1 - (1 - γ) ^ ℓ) ρ := by
  induction ℓ with
  | zero =>
    simp [ampDampChannel_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
    have hpn0 : 0 ≤ (1 - γ) ^ n := pow_nonneg h1γ n
    have hpn1 : (1 - γ) ^ n ≤ 1 := pow_le_one₀ h1γ (by linarith)
    rw [ampDampChannel_comp d h0 h1 (by linarith) (by linarith)]
    congr 1
    ring

private lemma tendsto_ampDampTransfer_iterate (d : ℕ) [NeZero d] {γ : ℝ}
    (hpos : 0 < γ) (h1 : γ ≤ 1) (a₀ b₀ x₀ y₀ : Fin d) :
    Tendsto (fun ℓ : ℕ ↦ ampDampTransfer d (1 - (1 - γ) ^ ℓ) a₀ b₀ x₀ y₀) atTop
      (𝓝 (if a₀ = 0 ∧ b₀ = 0 ∧ x₀ = y₀ then 1 else 0)) := by
  have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hγl_one : Tendsto (fun ℓ : ℕ ↦ 1 - (1 - γ) ^ ℓ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one h1γ_nn h1γ_lt)
  have hpeq : ∀ ℓ : ℕ, ampDampTransfer d (1 - (1 - γ) ^ ℓ) a₀ b₀ x₀ y₀ =
      if a₀ ≤ x₀ ∧ b₀ ≤ y₀ ∧ x₀.val - a₀.val = y₀.val - b₀.val then
        ((Real.sqrt ((Nat.choose x₀.val (x₀.val - a₀.val) : ℝ) *
            (Nat.choose y₀.val (y₀.val - b₀.val) : ℝ)) *
          Real.sqrt (((1 - γ) ^ ℓ) ^ a₀.val * ((1 - γ) ^ ℓ) ^ b₀.val) *
          (1 - (1 - γ) ^ ℓ) ^ (x₀.val - a₀.val) : ℝ) : ℂ)
      else 0 := by
    intro ℓ
    have hpn0 : 0 ≤ (1 - γ) ^ ℓ := pow_nonneg h1γ_nn ℓ
    have hpn1 : (1 - γ) ^ ℓ ≤ 1 := pow_le_one₀ h1γ_nn (by linarith)
    rw [ampDampTransfer_eval d (by linarith) (by linarith)]
    have hsub : 1 - (1 - (1 - γ) ^ ℓ) = (1 - γ) ^ ℓ := by ring
    simp [hsub]
  simp_rw [hpeq]
  by_cases hab : a₀ = 0 ∧ b₀ = 0
  · rcases hab with ⟨rfl, rfl⟩
    by_cases hxy : x₀ = y₀
    · subst hxy
      have h0x : (0 : Fin d) ≤ x₀ := Fin.zero_le x₀
      simp only [h0x, Fin.val_zero, Nat.sub_zero, and_self, ↓reduceIte,
        pow_zero, mul_one, Real.sqrt_one, Nat.choose_self, Nat.cast_one]
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (1 ^ x₀.val)).comp (hγl_one.pow x₀.val)
    · have hnot : ¬ ((0 : Fin d) ≤ x₀ ∧ (0 : Fin d) ≤ y₀ ∧
          x₀.val - (0 : Fin d).val = y₀.val - (0 : Fin d).val) := by
        rintro ⟨_, _, h⟩; exact hxy (Fin.ext (by simpa using h))
      simp only [hxy, hnot, and_false, ↓reduceIte]
      exact tendsto_const_nhds
  · have hnot0 : ¬ (a₀ = 0 ∧ b₀ = 0 ∧ x₀ = y₀) := fun h ↦ hab ⟨h.1, h.2.1⟩
    simp only [hnot0, ↓reduceIte]
    by_cases hc : a₀ ≤ x₀ ∧ b₀ ≤ y₀ ∧ x₀.val - a₀.val = y₀.val - b₀.val
    · refine Tendsto.congr (fun ℓ ↦ by split_ifs; rfl) ?_
      have hab_pos : 0 < a₀.val + b₀.val := by
        by_contra h0; apply hab
        exact ⟨Fin.ext (by rw [Fin.val_zero]; omega), Fin.ext (by rw [Fin.val_zero]; omega)⟩
      have hprod_pow : ∀ ℓ : ℕ,
          ((1 - γ) ^ ℓ) ^ a₀.val * ((1 - γ) ^ ℓ) ^ b₀.val =
            ((1 - γ) ^ (a₀.val + b₀.val)) ^ ℓ := by
        intro ℓ; rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm ℓ]
      have hbase_lt : (1 - γ) ^ (a₀.val + b₀.val) < 1 := pow_lt_one₀ h1γ_nn h1γ_lt (by omega)
      have hsqrt0 : Tendsto (fun ℓ : ℕ ↦
          Real.sqrt (((1 - γ) ^ ℓ) ^ a₀.val * ((1 - γ) ^ ℓ) ^ b₀.val)) atTop (𝓝 0) := by
        simp_rw [hprod_pow]
        simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg h1γ_nn _) hbase_lt)
      have hreal : Tendsto (fun ℓ : ℕ ↦
          Real.sqrt ((Nat.choose x₀.val (x₀.val - a₀.val) : ℝ) *
            (Nat.choose y₀.val (y₀.val - b₀.val) : ℝ)) *
          Real.sqrt (((1 - γ) ^ ℓ) ^ a₀.val * ((1 - γ) ^ ℓ) ^ b₀.val) *
          (1 - (1 - γ) ^ ℓ) ^ (x₀.val - a₀.val)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hsqrt0).mul (hγl_one.pow (x₀.val - a₀.val)))
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    · simp only [hc, ↓reduceIte]
      exact tendsto_const_nhds

/-- Convergence to the ground-state attractor `|0⟩⟨0|` for a single qudit (Sec. 3.1,
lines 657–662): for any `0 < γ ≤ 1` and any trace-1 matrix `ρ` (in particular any density matrix),
`Λ_γ^[ℓ](ρ) → |0⟩⟨0|` as `ℓ → ∞`. -/
theorem tendsto_ampDampChannel_iterate (d : ℕ) [NeZero d] {γ : ℝ} (hpos : 0 < γ) (h1 : γ ≤ 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (htr : ρ.trace = 1) :
    Tendsto (fun ℓ ↦ (ampDampChannel d γ)^[ℓ] ρ) atTop (𝓝 (pureState (ket (0 : Fin d)))) := by
  refine (continuous_id.matrixOf.tendsto _).comp
    (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_)
  simp_rw [ampDampChannel_iterate d hpos.le h1, ampDampChannel_apply_eq_sum_transfer]
  have hsum_lim :
      Tendsto (fun ℓ ↦ ∑ x : Fin d, ∑ y : Fin d,
          ampDampTransfer d (1 - (1 - γ) ^ ℓ) a b x y * ρ x y) atTop
        (𝓝 (∑ x : Fin d, ∑ y : Fin d,
          (if a = 0 ∧ b = 0 ∧ x = y then (1 : ℂ) else 0) * ρ x y)) :=
    tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦
      (tendsto_ampDampTransfer_iterate d hpos h1 a b x y).mul tendsto_const_nhds
  have hrhs : (∑ x : Fin d, ∑ y : Fin d,
        (if a = 0 ∧ b = 0 ∧ x = y then (1 : ℂ) else 0) * ρ x y) =
      pureState (ket (0 : Fin d)) a b := by
    rw [pureState_apply, ket_apply, ket_apply]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hinner : ∀ x : Fin d,
          (∑ y : Fin d, (if x = y then (1 : ℂ) else 0) * ρ x y) = ρ x x := fun x ↦ by simp
      simp only [true_and, ↓reduceIte, mul_one, star_one, hinner]
      exact htr
    · have hzero : ∀ x y : Fin d,
          (if a = 0 ∧ b = 0 ∧ x = y then (1 : ℂ) else 0) * ρ x y = 0 := fun x y ↦ by
        have hnot0 : ¬ (a = 0 ∧ b = 0 ∧ x = y) := fun h ↦ hab ⟨h.1, h.2.1⟩
        simp [hnot0]
      simp only [hzero, Finset.sum_const_zero]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb ↦ hab ⟨ha, hb⟩
        simp [ha, hb]
      · simp [ha]
  rw [hrhs] at hsum_lim
  exact hsum_lim

/-- Kraus operator `K_{\mathbf{i}} = ⊗_{v ∈ V} K_{i_v}` for `n` independent `d`-level qudits
under generalized amplitude damping (Sec. 3.1, lines 658–662). -/
noncomputable def multiAmpDampKraus (V : Type*) [Fintype V] (d : ℕ) (γ : ℝ)
    (k : V → Fin d) : Matrix (V → Fin d) (V → Fin d) ℂ :=
  Matrix.of fun a b ↦ ∏ v : V, ampDampKraus d γ (k v) (a v) (b v)

/-- Multi-qudit product amplitude damping channel `Λ_γ^{⊗ V}` (Sec. 3.1, lines 658–662). -/
noncomputable def multiAmpDampChannel (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) (γ : ℝ)
    (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) : Matrix (V → Fin d) (V → Fin d) ℂ :=
  ∑ k : V → Fin d, multiAmpDampKraus V d γ k * ρ * (multiAmpDampKraus V d γ k)ᴴ

private lemma multiAmpDampChannel_apply_eq_sum_prod (V : Type*) [Fintype V] [DecidableEq V]
    (d : ℕ) (γ : ℝ) (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) (a b : V → Fin d) :
    multiAmpDampChannel V d γ ρ a b =
      ∑ x : V → Fin d, ∑ y : V → Fin d,
        (∏ v : V, ampDampTransfer d γ (a v) (b v) (x v) (y v)) * ρ x y := by
  simp only [multiAmpDampChannel, multiAmpDampKraus, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  have hswap :
      (∑ k : V → Fin d, ∑ y : V → Fin d, ∑ x : V → Fin d,
        (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) * ρ x y *
          star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v))) =
      ∑ x : V → Fin d, ∑ y : V → Fin d, ∑ k : V → Fin d,
        (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) *
          star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v)) * ρ x y := by
    calc
      ∑ k : V → Fin d, ∑ y : V → Fin d, ∑ x : V → Fin d,
          (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) * ρ x y *
            star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v))
          = ∑ k : V → Fin d, ∑ x : V → Fin d, ∑ y : V → Fin d,
              (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) * ρ x y *
                star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v)) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ x : V → Fin d, ∑ k : V → Fin d, ∑ y : V → Fin d,
            (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) * ρ x y *
              star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v)) := Finset.sum_comm
      _ = ∑ x : V → Fin d, ∑ y : V → Fin d, ∑ k : V → Fin d,
            (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) *
              star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v)) * ρ x y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hprod :
      (∏ v : V, ampDampTransfer d γ (a v) (b v) (x v) (y v)) =
        ∑ k : V → Fin d,
          (∏ v : V, ampDampKraus d γ (k v) (a v) (x v)) *
            star (∏ v : V, ampDampKraus d γ (k v) (b v) (y v)) := by
    simp only [ampDampTransfer, Fintype.prod_sum, star_prod, Finset.prod_mul_distrib]
  rw [hprod, Finset.sum_mul]

/-- Multi-qudit Kraus completeness: `∑_k K_k† K_k = I`. -/
theorem sum_conjTranspose_mul_multiAmpDampKraus (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∑ k : V → Fin d, (multiAmpDampKraus V d γ k)ᴴ * multiAmpDampKraus V d γ k = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, multiAmpDampKraus,
    Matrix.of_apply, Matrix.one_apply]
  have hswap :
      (∑ k : V → Fin d, ∑ c : V → Fin d,
          star (∏ v : V, ampDampKraus d γ (k v) (c v) (a v)) *
            ∏ v : V, ampDampKraus d γ (k v) (c v) (b v)) =
      ∏ v : V, ∑ i : Fin d, ∑ c : Fin d,
        star (ampDampKraus d γ i c (a v)) * ampDampKraus d γ i c (b v) := by
    simp only [Fintype.prod_sum, star_prod, Finset.prod_mul_distrib]
  rw [hswap]
  have h1q : ∀ v : V,
      (∑ i : Fin d, ∑ c : Fin d,
          star (ampDampKraus d γ i c (a v)) * ampDampKraus d γ i c (b v)) =
        if a v = b v then 1 else 0 := by
    intro v
    have hv := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M (a v) (b v))
      (sum_conjTranspose_mul_ampDampKraus d h0 h1)
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using hv
  simp_rw [h1q]
  by_cases hab : a = b
  · subst hab; simp
  · have hex : ∃ v : V, a v ≠ b v := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rcases hex with ⟨v₀, hv₀⟩
    simp only [hab, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

/-- Multi-qudit `multiAmpDampChannel` preserves density matrices (CPTP). -/
theorem isDensityMatrix_multiAmpDampChannel (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {ρ : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (multiAmpDampChannel V d γ ρ) where
  posSemidef := by
    rw [multiAmpDampChannel]
    exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
      simpa [Matrix.mul_assoc] using hρ.posSemidef.mul_mul_conjTranspose_same
        (multiAmpDampKraus V d γ k)
  trace_eq_one := by
    rw [multiAmpDampChannel, Matrix.trace_sum]
    have hcyc : ∀ k : V → Fin d,
        (multiAmpDampKraus V d γ k * ρ * (multiAmpDampKraus V d γ k)ᴴ).trace =
          ((multiAmpDampKraus V d γ k)ᴴ * multiAmpDampKraus V d γ k * ρ).trace :=
      fun k ↦ Matrix.trace_mul_cycle _ _ _
    rw [Finset.sum_congr rfl fun k _ ↦ hcyc k, ← Matrix.trace_sum, ← Finset.sum_mul,
      sum_conjTranspose_mul_multiAmpDampKraus V d h0 h1, Matrix.one_mul, hρ.trace_eq_one]

private lemma sum4_swap {α : Type*} [Fintype α] (f : α → α → ℂ) (g : α → α → α → α → ℂ)
    (h : α → α → ℂ) :
    (∑ u : α, ∑ w : α, ∑ x : α, ∑ y : α, f u w * (g u w x y * h x y)) =
      ∑ x : α, ∑ y : α, (∑ u : α, ∑ w : α, f u w * g u w x y) * h x y := by
  simp_rw [Finset.sum_mul]
  calc
    ∑ u, ∑ w, ∑ x, ∑ y, f u w * (g u w x y * h x y)
        = ∑ u, ∑ x, ∑ w, ∑ y, f u w * (g u w x y * h x y) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ u, ∑ w, ∑ y, f u w * (g u w x y * h x y) := Finset.sum_comm
    _ = ∑ x, ∑ u, ∑ y, ∑ w, f u w * (g u w x y * h x y) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ u, ∑ w, f u w * g u w x y * h x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun w _ ↦ by ring

/-- Exact semigroup composition for `n`-qudit amplitude damping. -/
theorem multiAmpDampChannel_comp (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) {γ₁ γ₂ : ℝ}
    (h10 : 0 ≤ γ₁) (h11 : γ₁ ≤ 1) (h20 : 0 ≤ γ₂) (h21 : γ₂ ≤ 1)
    (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) :
    multiAmpDampChannel V d γ₁ (multiAmpDampChannel V d γ₂ ρ) =
      multiAmpDampChannel V d (1 - (1 - γ₁) * (1 - γ₂)) ρ := by
  ext a b
  rw [multiAmpDampChannel_apply_eq_sum_prod, multiAmpDampChannel_apply_eq_sum_prod]
  simp_rw [multiAmpDampChannel_apply_eq_sum_prod, Finset.mul_sum]
  rw [sum4_swap
    (fun u w ↦ ∏ v : V, ampDampTransfer d γ₁ (a v) (b v) (u v) (w v))
    (fun u w x y ↦ ∏ v : V, ampDampTransfer d γ₂ (u v) (w v) (x v) (y v))
    ρ]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  have hprod :
      (∏ v : V, ∑ u : Fin d, ∑ w : Fin d,
          ampDampTransfer d γ₁ (a v) (b v) u w * ampDampTransfer d γ₂ u w (x v) (y v)) =
      ∑ u : V → Fin d, ∑ w : V → Fin d,
        (∏ v : V, ampDampTransfer d γ₁ (a v) (b v) (u v) (w v)) *
          (∏ v : V, ampDampTransfer d γ₂ (u v) (w v) (x v) (y v)) := by
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [← hprod]
  refine Finset.prod_congr rfl fun v _ ↦ sum_ampDampTransfer_mul d h10 h11 h20 h21 _ _ _ _

/-- `multiAmpDampChannel V d 0` is the identity channel. -/
theorem multiAmpDampChannel_zero (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
    (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) :
    multiAmpDampChannel V d 0 ρ = ρ := by
  ext a b
  rw [multiAmpDampChannel_apply_eq_sum_prod]
  have h1q : ∀ (a₀ b₀ x₀ y₀ : Fin d),
      ampDampTransfer d 0 a₀ b₀ x₀ y₀ = if x₀ = a₀ ∧ y₀ = b₀ then 1 else 0 := by
    intro a₀ b₀ x₀ y₀
    rw [ampDampTransfer_eval d le_rfl zero_le_one]
    by_cases h : x₀ = a₀ ∧ y₀ = b₀
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      split_ifs with hc
      · have hax' : a₀.val ≤ x₀.val := hc.1
        have hby' : b₀.val ≤ y₀.val := hc.2.1
        have hpos : x₀.val - a₀.val ≠ 0 := by
          intro h0
          exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        simp only [zero_pow hpos, mul_zero, Complex.ofReal_zero]
      · rfl
  simp_rw [h1q]
  have hprod : ∀ x y : V → Fin d,
      (∏ v : V, if x v = a v ∧ y v = b v then (1 : ℂ) else 0) =
        if x = a ∧ y = b then 1 else 0 := by
    intro x y
    by_cases h : x = a ∧ y = b
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ v : V, ¬ (x v = a v ∧ y v = b v) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun v ↦ (hall v).1, funext fun v ↦ (hall v).2⟩
      rcases hex with ⟨v₀, hv₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
  simp_rw [hprod]
  have hinner : ∀ x : V → Fin d,
      (∑ y : V → Fin d, (if x = a ∧ y = b then (1 : ℂ) else 0) * ρ x y) =
        if x = a then ρ a b else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
  simp

/-- Closed-form iteration of `n`-qudit amplitude damping:
`(Λ_γ^{⊗ V})^[ℓ](ρ) = Λ_{1 - (1 - γ)^ℓ}^{⊗ V}(ρ)`. -/
theorem multiAmpDampChannel_iterate (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ℓ : ℕ) (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) :
    (multiAmpDampChannel V d γ)^[ℓ] ρ =
      multiAmpDampChannel V d (1 - (1 - γ) ^ ℓ) ρ := by
  induction ℓ with
  | zero => simp [multiAmpDampChannel_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
    have hpn0 : 0 ≤ (1 - γ) ^ n := pow_nonneg h1γ n
    have hpn1 : (1 - γ) ^ n ≤ 1 := pow_le_one₀ h1γ (by linarith)
    rw [multiAmpDampChannel_comp V d h0 h1 (by linarith) (by linarith)]
    congr 1
    ring

/-- Convergence to the `n`-qudit ground-state attractor `|00…0⟩⟨00…0|` (Sec. 3.1,
lines 658–662): for `0 < γ ≤ 1` and any trace-1 matrix `ρ`,
`(Λ_γ^{⊗ V})^[ℓ](ρ) → |00…0⟩⟨00…0|` as `ℓ → ∞`. -/
theorem tendsto_multiAmpDampChannel_iterate (V : Type*) [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] {γ : ℝ} (hpos : 0 < γ) (h1 : γ ≤ 1)
    {ρ : Matrix (V → Fin d) (V → Fin d) ℂ} (htr : ρ.trace = 1) :
    Tendsto (fun ℓ ↦ (multiAmpDampChannel V d γ)^[ℓ] ρ) atTop
      (𝓝 (pureState (ket (0 : V → Fin d)))) := by
  refine (continuous_id.matrixOf.tendsto _).comp
    (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_)
  simp_rw [multiAmpDampChannel_iterate V d hpos.le h1, multiAmpDampChannel_apply_eq_sum_prod]
  have hsum_lim :
      Tendsto (fun ℓ : ℕ ↦ ∑ x : V → Fin d, ∑ y : V → Fin d,
          (∏ v : V, ampDampTransfer d (1 - (1 - γ) ^ ℓ) (a v) (b v) (x v) (y v)) * ρ x y) atTop
        (𝓝 (∑ x : V → Fin d, ∑ y : V → Fin d,
          (∏ v : V, if a v = 0 ∧ b v = 0 ∧ x v = y v then (1 : ℂ) else 0) * ρ x y)) := by
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ ?_
    exact (tendsto_finsetProd _ fun v _ ↦
      tendsto_ampDampTransfer_iterate d hpos h1 (a v) (b v) (x v) (y v)).mul tendsto_const_nhds
  have hrhs :
      (∑ x : V → Fin d, ∑ y : V → Fin d,
        (∏ v : V, if a v = 0 ∧ b v = 0 ∧ x v = y v then (1 : ℂ) else 0) * ρ x y) =
      pureState (ket (0 : V → Fin d)) a b := by
    have hprod : ∀ x y : V → Fin d,
        (∏ v : V, if a v = 0 ∧ b v = 0 ∧ x v = y v then (1 : ℂ) else 0) =
          if a = 0 ∧ b = 0 ∧ x = y then 1 else 0 := by
      intro x y
      by_cases h : a = 0 ∧ b = 0 ∧ x = y
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ v : V, ¬ (a v = 0 ∧ b v = 0 ∧ x v = y v) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun v ↦ (hall v).1, funext fun v ↦ (hall v).2.1,
            funext fun v ↦ (hall v).2.2⟩
        rcases hex with ⟨v₀, hv₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
    simp_rw [hprod]
    rw [pureState_apply, ket_apply, ket_apply]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hinner : ∀ x : V → Fin d,
          (∑ y : V → Fin d, (if x = y then (1 : ℂ) else 0) * ρ x y) = ρ x x := fun x ↦ by
        simp
      simp only [true_and, ↓reduceIte, mul_one, star_one, hinner]
      exact htr
    · have hzero : ∀ x y : V → Fin d,
          (if a = 0 ∧ b = 0 ∧ x = y then (1 : ℂ) else 0) * ρ x y = 0 := fun x y ↦ by
        have hnot0 : ¬ (a = 0 ∧ b = 0 ∧ x = y) := fun h ↦ hab ⟨h.1, h.2.1⟩
        simp [hnot0]
      simp only [hzero, Finset.sum_const_zero]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb ↦ hab ⟨ha, hb⟩
        simp [ha, hb]
      · simp [ha]
  rw [hrhs] at hsum_lim
  exact hsum_lim

private lemma abs_exp_sub_one_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have hlo : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hlo]
  rcases le_total 0 x with hx0 | hx0
  · have hx1 : x ≤ 1 := (le_abs_self x).trans hx
    have hb := Real.exp_bound' hx0 hx1 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    nlinarith [sq_nonneg x]
  · let y := -x
    have hy0 : 0 ≤ y := neg_nonneg.mpr hx0
    have hy1 : y ≤ 1 := by
      have := neg_le_abs x
      linarith
    have hpos : 0 < 1 - y + y ^ 2 := by nlinarith
    have hmul : 1 ≤ (1 - y + y ^ 2) * Real.exp y := by
      have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h2 : (1 - y + y ^ 2) * (1 + y) ≤ (1 - y + y ^ 2) * Real.exp y :=
        mul_le_mul_of_nonneg_left h1 hpos.le
      nlinarith [pow_nonneg hy0 3]
    have hexp_le : Real.exp x ≤ 1 - y + y ^ 2 := by
      have he : Real.exp x = (Real.exp y)⁻¹ := by
        simp [y, Real.exp_neg]
      rw [he]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos y)).mpr (by linarith)
    dsimp [y] at hexp_le
    linarith

private lemma exp_linear_rem_isBigO (c : ℝ) :
    (fun t : ℝ ↦ Real.exp (c * t) - 1 - c * t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c ^ 2, ?_⟩
  let δ : ℝ := (|c| + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hct : |c * t| ≤ 1 := by
    rw [abs_mul]
    have hlt : |c| * |t| ≤ |c| * δ := mul_le_mul_of_nonneg_left ht.le (abs_nonneg c)
    have h1 : |c| * δ ≤ 1 := by
      dsimp [δ]
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith
    exact hlt.trans h1
  have hbd := abs_exp_sub_one_sub_le_sq hct
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t)]
  calc
    |Real.exp (c * t) - 1 - c * t| ≤ (c * t) ^ 2 := hbd
    _ = c ^ 2 * t ^ 2 := by ring

/-- Short-time single-loss transition probability (Sec. 3.1, lines 652–653):
with `γ(t) = 1 - exp(-κ t)`, the probability `j (1 - γ(t))^{j - 1} γ(t)` of transitioning
`|j⟩ → |j - 1⟩` satisfies `j (1 - γ(t))^{j-1} γ(t) = j κ t + O(t²)` as `t → 0`. -/
theorem shortTime_singleLoss_isBigO (j : ℕ) (hj : 1 ≤ j) (κ : ℝ) :
    (fun t : ℝ ↦
      (j : ℝ) * (1 - (1 - Real.exp (-κ * t))) ^ (j - 1) * (1 - Real.exp (-κ * t)) -
        (j : ℝ) * κ * t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  have heq :
      (fun t : ℝ ↦
        (j : ℝ) * (1 - (1 - Real.exp (-κ * t))) ^ (j - 1) * (1 - Real.exp (-κ * t)) -
          (j : ℝ) * κ * t) =
      fun t : ℝ ↦
        (j : ℝ) *
          ((Real.exp ((-((j - 1 : ℕ) : ℝ) * κ) * t) - 1 - (-((j - 1 : ℕ) : ℝ) * κ) * t) -
            (Real.exp ((-(j : ℝ) * κ) * t) - 1 - (-(j : ℝ) * κ) * t)) := by
    ext t
    have h1 : 1 - (1 - Real.exp (-κ * t)) = Real.exp (-κ * t) := by ring
    have hpow1 : (Real.exp (-κ * t)) ^ (j - 1) = Real.exp ((-((j - 1 : ℕ) : ℝ) * κ) * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hjcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
    have hpow2 : (Real.exp (-κ * t)) ^ (j - 1) * Real.exp (-κ * t) =
        Real.exp ((-(j : ℝ) * κ) * t) := by
      rw [hpow1, ← Real.exp_add]
      congr 1
      rw [← hjcast]
      ring
    rw [h1]
    calc
      (j : ℝ) * Real.exp (-κ * t) ^ (j - 1) * (1 - Real.exp (-κ * t)) - (j : ℝ) * κ * t
          = (j : ℝ) * (Real.exp (-κ * t) ^ (j - 1) -
              Real.exp (-κ * t) ^ (j - 1) * Real.exp (-κ * t)) - (j : ℝ) * κ * t := by ring
      _ = (j : ℝ) * (Real.exp ((-((j - 1 : ℕ) : ℝ) * κ) * t) -
            Real.exp ((-(j : ℝ) * κ) * t)) - (j : ℝ) * κ * t := by rw [hpow2, hpow1]
      _ = (j : ℝ) *
            ((Real.exp ((-((j - 1 : ℕ) : ℝ) * κ) * t) - 1 - (-((j - 1 : ℕ) : ℝ) * κ) * t) -
              (Real.exp ((-(j : ℝ) * κ) * t) - 1 - (-(j : ℝ) * κ) * t)) := by
            have : (j : ℝ) * (((j : ℝ) - ((j - 1 : ℕ) : ℝ)) * κ * t) = (j : ℝ) * κ * t := by
              rw [show (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 by linarith]
              ring
            linarith
  rw [heq]
  exact ((exp_linear_rem_isBigO (-((j - 1 : ℕ) : ℝ) * κ)).sub
    (exp_linear_rem_isBigO (-(j : ℝ) * κ))).const_mul_left (j : ℝ)

end Papers.arxiv_2606_28234
