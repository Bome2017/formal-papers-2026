module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Grover, "A λ-Resonance Theorem for
   Constrained QAOA: Spectral Structure and Recurrence Bounds", arXiv:2607.09927,
   https://arxiv.org/abs/2607.09927, DOI: https://doi.org/10.1088/2058-9565/aebe5b. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2607_09927.Setting
public import Papers.arxiv_2607_09927.TrigPoly

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path Expansion, λ-Resonance Theorem, Coefficient Structure, and Torus Picture

Formalizes Sections 3.2–3.4 of Krit Grover, *A λ-Resonance Theorem for Constrained QAOA: Spectral
Structure and Recurrence Bounds* (`arXiv:2607.09927`):

* **Lemma 3 (`lem:path`, `eq:pathgroup`, `eq:Bv`)** — Path expansion and phase factorization of the
  QAOA amplitude `⟨y|ψ(λ)⟩` into `λ`-free partial amplitudes `B_v(y)`.
* **Theorem 1 (`thm:main`, `eq:thm`, `eq:Aomega`)** — The `λ`-Resonance Theorem expressing `F(λ)` as
  a finite real trigonometric polynomial supported on the `γ`-generated integer lattice `Ω`, with
  `A_{-ω} = A_ω^*` and `F(λ) ∈ [0, 1]`.
* **Proposition 1 (`prop:coeff`)** — Coefficient structure: `A_0` is real and equals the Bohr mean
  of `F`, `‖A_ω‖ ≤ A_0`, and `A_0 ≤ 1` (both unconditionally for `A_ω` and for lattice-indexed
  coefficients `A_m` under frequency distinctness).
* **Lemma 4 (`lem:torus`)** — Representation of `F(λ)` as the restriction along
  `λ ↦ (γ_1 λ mod 2π, ..., γ_p λ mod 2π)` of a `[0, 1]`-valued Fourier polynomial `G` on the
  `p`-torus `(Fin p → AddCircle (2 * π))` with coordinate frequencies bounded by `v_max`.

## Main definitions

* `Papers.arxiv_2607_09927.partialAmplitude` — partial amplitude `B_v(y)` (`eq:Bv`).
* `Papers.arxiv_2607_09927.latticeBox` — integer box `{-M, ..., M}^p`.
* `Papers.arxiv_2607_09927.freqLattice` — frequency lattice `Ω` (`eq:thm`).
* `Papers.arxiv_2607_09927.resonanceCoeff` — spectral coefficient `A_ω` (`eq:Aomega`).
* `Papers.arxiv_2607_09927.latticeCoeff` — lattice-indexed Fourier coefficient `A_m`.
* `Papers.arxiv_2607_09927.resonanceTrigPoly` — `F(λ)` packaged as `ℝ →₀ ℂ`.
* `Papers.arxiv_2607_09927.torusFeasibleFraction` — torus lift `G : (Fin p → AddCircle (2π)) → ℝ`.

## Main results

* `Papers.arxiv_2607_09927.qaoaState_path_expansion` — Lemma 3 (`lem:path`).
* `Papers.arxiv_2607_09927.lambda_resonance_theorem` — Theorem 1 (`thm:main`).
* `Papers.arxiv_2607_09927.coeff_structure` — Proposition 1 (`prop:coeff`, general `A_ω`).
* `Papers.arxiv_2607_09927.coeff_structure_lattice` — Prop. 1 (`prop:coeff`, distinct `γ·m`).
* `Papers.arxiv_2607_09927.torus_representation` — Lemma 4 (`lem:torus`).
-/

public section

namespace Papers.arxiv_2607_09927

open Complex Filter MeasureTheory Topology

/-! ### Section 3.2: Path expansion and phase factorization (Lemma 3) -/

/-- Next bitstring along a path `x : Fin p → Bitstring n` with terminal vertex `y`
(`x_{p+1} ≡ y` in `eq:Bv`). -/
def pathNext {n p : ℕ} (x : Fin p → Bitstring n) (y : Bitstring n) (k : Fin p) : Bitstring n :=
  if h : k.1 + 1 < p then x ⟨k.1 + 1, h⟩ else y

/-- `λ`-free partial amplitude `B_v(y)` for violation profile `pv : Fin p → Fin (vMax v + 1)`
(`eq:Bv`, `main.tex:342-349`). -/
noncomputable def partialAmplitude {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (pv : Fin p → Fin (vMax v + 1)) (y : Bitstring n) : ℂ :=
  ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
    ∑ x ∈ Finset.univ.filter (fun x : Fin p → Bitstring n ↦ ∀ k : Fin p, v (x k) = (pv k : ℕ)),
      ∏ k : Fin p,
        mixer n (β k) (pathNext x y k) (x k) * Complex.exp (-I * (γ k : ℂ) * (C (x k) : ℂ))

private def finSnocEquiv {α : Type*} (p : ℕ) : (Fin p → α) × α ≃ (Fin (p + 1) → α) where
  toFun pair := Fin.snoc pair.1 pair.2
  invFun f := (fun k ↦ f k.castSucc, f (Fin.last p))
  left_inv := by
    rintro ⟨g, a⟩
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

private lemma pathNext_snoc_castSucc {n p : ℕ} (x : Fin p → Bitstring n) (xl y : Bitstring n)
    (k : Fin p) :
    pathNext (Fin.snoc x xl) y k.castSucc = pathNext x xl k := by
  unfold pathNext
  have hk : k.castSucc.1 + 1 < p + 1 := Nat.succ_lt_succ k.2
  simp only [hk, ↓reduceDIte]
  by_cases hlt : k.1 + 1 < p
  · simp only [hlt, ↓reduceDIte]
    have hidx : (⟨k.castSucc.1 + 1, hk⟩ : Fin (p + 1)) = (⟨k.1 + 1, hlt⟩ : Fin p).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
  · simp only [hlt, ↓reduceDIte]
    have heq : k.1 + 1 = p := by omega
    have hidx : (⟨k.castSucc.1 + 1, hk⟩ : Fin (p + 1)) = Fin.last p := by
      ext; simpa using heq
    rw [hidx, Fin.snoc_last]

private lemma pathNext_snoc_last {n p : ℕ} (x : Fin p → Bitstring n) (xl y : Bitstring n) :
    pathNext (Fin.snoc x xl) y (Fin.last p) = y := by
  unfold pathNext
  simp

private lemma partialAmplitude_snoc {n p : ℕ} (β γ : Fin (p + 1) → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (pv' : Fin p → Fin (vMax v + 1)) (vl : Fin (vMax v + 1))
    (y : Bitstring n) :
    partialAmplitude β γ C v (Fin.snoc pv' vl) y =
      ∑ xl ∈ Finset.univ.filter (fun xl : Bitstring n ↦ v xl = (vl : ℕ)),
        mixer n (β (Fin.last p)) y xl *
          Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ)) *
          partialAmplitude (fun k ↦ β k.castSucc) (fun k ↦ γ k.castSucc) C v pv' xl := by
  let pv : Fin (p + 1) → Fin (vMax v + 1) := Fin.snoc pv' vl
  change partialAmplitude β γ C v pv y = _
  unfold partialAmplitude
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (finSnocEquiv p), Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xl _ ↦ ?_
  rw [Finset.sum_filter]
  dsimp only [finSnocEquiv]
  by_cases hxl : v xl = (vl : ℕ)
  · simp only [hxl, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    let xs : Fin (p + 1) → Bitstring n := Fin.snoc x' xl
    have hall : (∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ)) ↔
        ∀ k : Fin p, v (x' k) = (pv' k : ℕ) := by
      constructor
      · intro h k
        have hk := h k.castSucc
        simpa [xs, pv, Fin.snoc_castSucc] using hk
      · intro h k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa [xs, pv, Fin.snoc_last] using hxl
        · simpa [xs, pv, Fin.snoc_castSucc] using h i
    by_cases hx' : ∀ k : Fin p, v (x' k) = (pv' k : ℕ)
    · have hall' : ∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) := hall.mpr hx'
      change ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
          (if ∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) then
            ∏ k : Fin (p + 1),
              mixer n (β k) (pathNext xs y k) (xs k) *
                Complex.exp (-I * (γ k : ℂ) * (C (xs k) : ℂ))
          else 0) = _
      simp only [hall', hx', implies_true, ↓reduceIte, Fin.prod_univ_castSucc, xs,
        Fin.snoc_castSucc, Fin.snoc_last, pathNext_snoc_castSucc, pathNext_snoc_last]
      ring
    · have hnot : ¬∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) := fun h ↦ hx' (hall.mp h)
      change ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
          (if ∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) then _ else 0) = _
      simp only [hnot, hx', ↓reduceIte]
      ring
  · simp only [hxl, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    let xs : Fin (p + 1) → Bitstring n := Fin.snoc x' xl
    have hnot : ¬∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) := by
      intro h
      have hl := h (Fin.last p)
      simp only [xs, pv, Fin.snoc_last] at hl
      exact hxl hl
    change ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) *
        (if ∀ k : Fin (p + 1), v (xs k) = (pv k : ℕ) then _ else 0) = 0
    simp [hnot]

/-- Generalized path expansion for `torusQaoaState p β γ C v θ`. -/
theorem torusQaoaState_path_expansion {n : ℕ} (p : ℕ) :
    ∀ (β γ : Fin p → ℝ) (C : Bitstring n → ℝ) (v : Bitstring n → ℕ)
      (θ : Fin p → ℝ) (y : Bitstring n),
      (torusQaoaState p β γ C v θ).ofLp y =
        ∑ pv : Fin p → Fin (vMax v + 1),
          Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
            partialAmplitude β γ C v pv y := by
  induction p with
  | zero =>
    intro β γ C v θ y
    rw [torusQaoaState_zero, plusState_ofLp]
    simp [partialAmplitude, Finset.univ_unique]
  | succ p ih =>
    intro β γ C v θ y
    let β' : Fin p → ℝ := fun k ↦ β k.castSucc
    let γ' : Fin p → ℝ := fun k ↦ γ k.castSucc
    let θ' : Fin p → ℝ := fun k ↦ θ k.castSucc
    let prev := torusQaoaState p β' γ' C v θ'
    have hih := ih β' γ' C v θ'
    have hstep : (torusQaoaState (p + 1) β γ C v θ).ofLp y =
        ∑ xl : Bitstring n,
          mixer n (β (Fin.last p)) y xl *
            Complex.exp (-I * ((γ (Fin.last p) : ℂ) * (C xl : ℂ) +
              (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
            prev.ofLp xl := by
      rw [torusQaoaState_succ, applyMatrix_ofLp]
      refine Finset.sum_congr rfl fun xl _ ↦ ?_
      rw [applyMatrix_ofLp, phaseSeparator_eq_diagonal]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, mul_assoc, prev, β', γ', θ']
    rw [hstep, ← Equiv.sum_comp (finSnocEquiv p), Fintype.sum_prod_type]
    calc ∑ xl : Bitstring n,
            mixer n (β (Fin.last p)) y xl *
              Complex.exp (-I * ((γ (Fin.last p) : ℂ) * (C xl : ℂ) +
                (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              prev.ofLp xl
        = ∑ xl : Bitstring n,
            ∑ pv' : Fin p → Fin (vMax v + 1),
              Complex.exp (-I * (∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ) +
                (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              (mixer n (β (Fin.last p)) y xl *
                Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ)) *
                partialAmplitude β' γ' C v pv' xl) := by
          refine Finset.sum_congr rfl fun xl _ ↦ ?_
          rw [hih xl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun pv' _ ↦ ?_
          have hexp : Complex.exp (-I * ((γ (Fin.last p) : ℂ) * (C xl : ℂ) +
                (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              Complex.exp (-I * ∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ)) =
              Complex.exp (-I * (∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ) +
                (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          calc mixer n (β (Fin.last p)) y xl *
                Complex.exp (-I * ((γ (Fin.last p) : ℂ) * (C xl : ℂ) +
                  (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
                (Complex.exp (-I * ∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ)) *
                  partialAmplitude β' γ' C v pv' xl)
              = mixer n (β (Fin.last p)) y xl *
                (Complex.exp (-I * ((γ (Fin.last p) : ℂ) * (C xl : ℂ) +
                  (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
                  Complex.exp (-I * ∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ))) *
                partialAmplitude β' γ' C v pv' xl := by ring
            _ = mixer n (β (Fin.last p)) y xl *
                (Complex.exp (-I * (∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ) +
                  (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
                  Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ))) *
                partialAmplitude β' γ' C v pv' xl := by rw [hexp]
            _ = _ := by ring
      _ = ∑ pv' : Fin p → Fin (vMax v + 1),
            ∑ xl : Bitstring n,
              Complex.exp (-I * (∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ) +
                (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              (mixer n (β (Fin.last p)) y xl *
                Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ)) *
                partialAmplitude β' γ' C v pv' xl) := Finset.sum_comm
      _ = ∑ pv' : Fin p → Fin (vMax v + 1),
            ∑ vl : Fin (vMax v + 1),
              Complex.exp (-I * ∑ k : Fin (p + 1),
                  (θ k : ℂ) * (((finSnocEquiv (α := Fin (vMax v + 1)) p (pv', vl) k : ℕ) : ℂ))) *
                partialAmplitude β γ C v (finSnocEquiv p (pv', vl)) y := by
          refine Finset.sum_congr rfl fun pv' _ ↦ ?_
          have hfiber := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Bitstring n)))
            (t := (Finset.univ : Finset (Fin (vMax v + 1))))
            (g := fun xl : Bitstring n ↦
              (⟨v xl, Nat.lt_succ_of_le (le_vMax v xl)⟩ : Fin (vMax v + 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun xl ↦ Complex.exp (-I * (∑ k : Fin p, (θ' k : ℂ) * ((pv' k : ℕ) : ℂ) +
              (θ (Fin.last p) : ℂ) * (v xl : ℂ))) *
              (mixer n (β (Fin.last p)) y xl *
                Complex.exp (-I * (γ (Fin.last p) : ℂ) * (C xl : ℂ)) *
                partialAmplitude β' γ' C v pv' xl))
          rw [← hfiber]
          refine Finset.sum_congr rfl fun vl _ ↦ ?_
          change _ =
            Complex.exp (-I * ∑ k : Fin (p + 1),
                (θ k : ℂ) * ((Fin.snoc (α := fun _ ↦ Fin (vMax v + 1)) pv' vl k : ℕ) : ℂ)) *
              partialAmplitude β γ C v (Fin.snoc pv' vl) y
          rw [partialAmplitude_snoc β γ C v pv' vl y, Finset.mul_sum]
          have hfilt : (Finset.univ.filter fun xl : Bitstring n ↦
                (⟨v xl, Nat.lt_succ_of_le (le_vMax v xl)⟩ : Fin (vMax v + 1)) = vl) =
              Finset.univ.filter (fun xl : Bitstring n ↦ v xl = (vl : ℕ)) := by
            ext xl; simp [Fin.ext_iff]
          rw [hfilt]
          refine Finset.sum_congr rfl fun xl hxl ↦ ?_
          have hvx : v xl = (vl : ℕ) := (Finset.mem_filter.mp hxl).2
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hvx, β', γ', θ']

/-- **Lemma 3 (`lem:path`, `eq:pathgroup`, `eq:Bv`)**: Path expansion and phase factorization of
the QAOA amplitude:
`⟨y|ψ(λ)⟩ = ∑_{v ∈ {0, ..., v_max}^p} exp (-I * λ * (γ · v)) * B_v(y)`. -/
theorem qaoaState_path_expansion {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) (y : Bitstring n) :
    (qaoaState β γ C v lam).ofLp y =
      ∑ pv : Fin p → Fin (vMax v + 1),
        Complex.exp (-I * (lam : ℂ) * ∑ k : Fin p, (γ k : ℂ) * ((pv k : ℕ) : ℂ)) *
          partialAmplitude β γ C v pv y := by
  rw [qaoaState_eq_torusQaoaState, torusQaoaState_path_expansion]
  refine Finset.sum_congr rfl fun pv _ ↦ ?_
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-! ### Section 3.3: Frequency lattice, coefficients, and Theorem 1 -/

/-- Integer box `{-M, ..., M}^p ⊂ ℤ^p`. -/
def latticeBox (p M : ℕ) : Finset (Fin p → ℤ) :=
  Fintype.piFinset fun _ : Fin p ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem mem_latticeBox {p M : ℕ} {m : Fin p → ℤ} :
    m ∈ latticeBox p M ↔ ∀ k : Fin p, |m k| ≤ (M : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem card_latticeBox (p M : ℕ) : (latticeBox p M).card = (2 * M + 1) ^ p := by
  unfold latticeBox
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem zero_mem_latticeBox (p M : ℕ) : (0 : Fin p → ℤ) ∈ latticeBox p M := by
  rw [mem_latticeBox]
  intro k
  simp

theorem neg_mem_latticeBox {p M : ℕ} {m : Fin p → ℤ} (hm : m ∈ latticeBox p M) :
    -m ∈ latticeBox p M := by
  rw [mem_latticeBox] at hm ⊢
  intro k
  simpa using hm k

theorem sub_profiles_mem_latticeBox {p M : ℕ} (pv pv' : Fin p → Fin (M + 1)) :
    (fun k : Fin p ↦ (pv k : ℤ) - (pv' k : ℤ)) ∈ latticeBox p M := by
  rw [mem_latticeBox]
  intro k
  have h1 : (pv k : ℤ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (pv k).2
  have h2 : (pv' k : ℤ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (pv' k).2
  have h3 : (0 : ℤ) ≤ pv k := Nat.cast_nonneg _
  have h4 : (0 : ℤ) ≤ pv' k := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Angular frequency lattice `Ω = {∑_k γ_k m_k | m_k ∈ ℤ, |m_k| ≤ M}` (`eq:thm`). -/
noncomputable def freqLattice {p : ℕ} (γ : Fin p → ℝ) (M : ℕ) : Finset ℝ :=
  (latticeBox p M).image fun m ↦ ∑ k : Fin p, γ k * (m k : ℝ)

theorem zero_mem_freqLattice {p : ℕ} (γ : Fin p → ℝ) (M : ℕ) : 0 ∈ freqLattice γ M := by
  unfold freqLattice
  refine Finset.mem_image.mpr ⟨0, zero_mem_latticeBox p M, by simp⟩

theorem neg_mem_freqLattice {p : ℕ} {γ : Fin p → ℝ} {M : ℕ} {ω : ℝ}
    (hω : ω ∈ freqLattice γ M) : -ω ∈ freqLattice γ M := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hω
  refine Finset.mem_image.mpr ⟨-m, neg_mem_latticeBox hm, ?_⟩
  simp [Finset.sum_neg_distrib]

theorem card_freqLattice_le {p : ℕ} (γ : Fin p → ℝ) (M : ℕ) :
    (freqLattice γ M).card ≤ (2 * M + 1) ^ p := by
  calc (freqLattice γ M).card ≤ (latticeBox p M).card := Finset.card_image_le
    _ = (2 * M + 1) ^ p := card_latticeBox p M

theorem abs_le_phaseBudget_of_mem_freqLattice {p : ℕ} {γ : Fin p → ℝ} {M : ℕ} {ω : ℝ}
    (hω : ω ∈ freqLattice γ M) :
    |ω| ≤ (M : ℝ) * ∑ k : Fin p, |γ k| := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hω
  rw [mem_latticeBox] at hm
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, mul_comm (M : ℝ)]
  have hmk : |(m k : ℝ)| ≤ (M : ℝ) := by
    have : (|m k| : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm k
    simpa [Int.cast_abs] using this
  gcongr

/-- Lattice-indexed Fourier coefficient `A_m` (`main.tex:513-514`). -/
noncomputable def latticeCoeff {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (m : Fin p → ℤ) : ℂ :=
  ∑ pv : Fin p → Fin (vMax v + 1), ∑ pv' : Fin p → Fin (vMax v + 1),
    if (fun k : Fin p ↦ (pv k : ℤ) - (pv' k : ℤ)) = m then
      ∑ y ∈ feasibleSet v, partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)
    else 0

/-- Frequency-indexed spectral coefficient `A_ω` (`eq:Aomega`, `main.tex:401-406`). -/
noncomputable def resonanceCoeff {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (ω : ℝ) : ℂ :=
  ∑ pv : Fin p → Fin (vMax v + 1), ∑ pv' : Fin p → Fin (vMax v + 1),
    if (∑ k : Fin p, γ k * ((pv k : ℤ) - (pv' k : ℤ) : ℝ)) = ω then
      ∑ y ∈ feasibleSet v, partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)
    else 0

theorem resonanceCoeff_eq_sum_latticeCoeff {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (ω : ℝ) :
    resonanceCoeff β γ C v ω =
      ∑ m ∈ (latticeBox p (vMax v)).filter (fun m ↦ ∑ k : Fin p, γ k * (m k : ℝ) = ω),
        latticeCoeff β γ C v m := by
  classical
  symm
  unfold resonanceCoeff latticeCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pv _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pv' _ ↦ ?_
  set d : Fin p → ℤ := fun k ↦ (pv k : ℤ) - (pv' k : ℤ)
  have hd_mem : d ∈ latticeBox p (vMax v) := sub_profiles_mem_latticeBox pv pv'
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, hd_mem, true_and, d, Int.cast_sub, Int.cast_natCast]

/-- Hermitian symmetry `A_{-ω} = A_ω^*` (Theorem 1, `thm:main`). -/
theorem resonanceCoeff_neg {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (ω : ℝ) :
    resonanceCoeff β γ C v (-ω) = star (resonanceCoeff β γ C v ω) := by
  unfold resonanceCoeff
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pv _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun pv' _ ↦ ?_
  have hneg : (∑ k : Fin p, γ k * ((pv' k : ℤ) - (pv k : ℤ) : ℝ)) = -ω ↔
      (∑ k : Fin p, γ k * ((pv k : ℤ) - (pv' k : ℤ) : ℝ)) = ω := by
    have hsum : ∑ k : Fin p, γ k * ((pv' k : ℤ) - (pv k : ℤ) : ℝ) =
        -(∑ k : Fin p, γ k * ((pv k : ℤ) - (pv' k : ℤ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, neg_inj]
  by_cases h : (∑ k : Fin p, γ k * ((pv k : ℤ) - (pv' k : ℤ) : ℝ)) = ω
  · have h' : (∑ k : Fin p, γ k * ((pv' k : ℤ) - (pv k : ℤ) : ℝ)) = -ω := hneg.mpr h
    simp only [h', h, ↓reduceIte, star_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  · have h' : ¬(∑ k : Fin p, γ k * ((pv' k : ℤ) - (pv k : ℤ) : ℝ)) = -ω :=
      fun hc ↦ h (hneg.mp hc)
    simp only [h', h, ↓reduceIte, star_zero]

theorem latticeCoeff_neg {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (m : Fin p → ℤ) :
    latticeCoeff β γ C v (-m) = star (latticeCoeff β γ C v m) := by
  unfold latticeCoeff
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pv _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun pv' _ ↦ ?_
  have hneg : ((fun k : Fin p ↦ (pv' k : ℤ) - (pv k : ℤ)) = -m) ↔
      ((fun k : Fin p ↦ (pv k : ℤ) - (pv' k : ℤ)) = m) := by
    constructor <;> intro h <;> ext k <;> have hk := congr_fun h k <;> simp at hk ⊢ <;> omega
  by_cases h : (fun k : Fin p ↦ (pv k : ℤ) - (pv' k : ℤ)) = m
  · have h' : (fun k : Fin p ↦ (pv' k : ℤ) - (pv k : ℤ)) = -m := hneg.mpr h
    simp only [h', h, ↓reduceIte, star_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  · have h' : ¬(fun k : Fin p ↦ (pv' k : ℤ) - (pv k : ℤ)) = -m := fun hc ↦ h (hneg.mp hc)
    simp only [h', h, ↓reduceIte, star_zero]

/-- Raw torus feasible probability `G_raw(θ) = measureProb (torusQaoaState p β γ C v θ) ℱ`. -/
noncomputable def torusFeasibleFractionRaw {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) : ℝ :=
  Cslib.Quantum.measureProb (torusQaoaState p β γ C v θ) (feasibleSet v)

/-- `feasibleFraction` equals `torusFeasibleFractionRaw` at `θ_k = γ_k λ`. -/
theorem feasibleFraction_eq_torusFeasibleFractionRaw {n p : ℕ} (β γ : Fin p → ℝ)
    (C : Bitstring n → ℝ) (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β γ C v lam =
      torusFeasibleFractionRaw β γ C v (fun k ↦ γ k * lam) := by
  rw [feasibleFraction_eq_measureProb, qaoaState_eq_torusQaoaState]
  rfl

theorem torusFeasibleFractionRaw_mem_Icc {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) :
    torusFeasibleFractionRaw β γ C v θ ∈ Set.Icc 0 1 := by
  refine ⟨Cslib.Quantum.measureProb_nonneg _ _, ?_⟩
  calc torusFeasibleFractionRaw β γ C v θ
      ≤ Cslib.Quantum.measureProb (torusQaoaState p β γ C v θ) Finset.univ :=
        Cslib.Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖torusQaoaState p β γ C v θ‖ ^ 2 := Cslib.Quantum.measureProb_univ _
    _ = 1 := by rw [norm_torusQaoaState]; norm_num

/-- Fourier series expansion of `torusFeasibleFractionRaw` over `latticeBox p (vMax v)`. -/
theorem torusFeasibleFractionRaw_eq_sum {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) :
    (torusFeasibleFractionRaw β γ C v θ : ℂ) =
      ∑ m ∈ latticeBox p (vMax v),
        latticeCoeff β γ C v m * ∏ k : Fin p, Complex.exp (-I * (m k : ℂ) * (θ k : ℂ)) := by
  classical
  unfold torusFeasibleFractionRaw Cslib.Quantum.measureProb
  push_cast
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnorm_sq, torusQaoaState_path_expansion]
  calc ∑ y ∈ feasibleSet v,
        (∑ pv : Fin p → Fin (vMax v + 1),
          Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
            partialAmplitude β γ C v pv y) *
        star (∑ pv' : Fin p → Fin (vMax v + 1),
          Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv' k : ℕ) : ℂ)) *
            partialAmplitude β γ C v pv' y)
      = ∑ pv : Fin p → Fin (vMax v + 1), ∑ pv' : Fin p → Fin (vMax v + 1),
          (∏ k : Fin p, Complex.exp (-I * (((pv k : ℤ) - (pv' k : ℤ) : ℤ) : ℂ) * (θ k : ℂ))) *
          ∑ y ∈ feasibleSet v,
            partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y) := by
        have hy : ∀ y ∈ feasibleSet v,
            (∑ pv : Fin p → Fin (vMax v + 1),
              Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
                partialAmplitude β γ C v pv y) *
            star (∑ pv' : Fin p → Fin (vMax v + 1),
              Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv' k : ℕ) : ℂ)) *
                partialAmplitude β γ C v pv' y) =
            ∑ pv : Fin p → Fin (vMax v + 1), ∑ pv' : Fin p → Fin (vMax v + 1),
              (∏ k : Fin p, Complex.exp (-I * (((pv k : ℤ) - (pv' k : ℤ) : ℤ) : ℂ) * (θ k : ℂ))) *
              (partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)) := by
          intro y _
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun pv _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun pv' _ ↦ ?_
          rw [star_mul']
          have hexp : Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
              star (Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv' k : ℕ) : ℂ))) =
              ∏ k : Fin p,
                Complex.exp (-I * (((pv k : ℤ) - (pv' k : ℤ) : ℤ) : ℂ) * (θ k : ℂ)) := by
            change _ * (starRingEnd ℂ) (Complex.exp _) = _
            rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
            congr 1
            simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
              map_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring
          calc Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
                partialAmplitude β γ C v pv y *
                (star (Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv' k : ℕ) : ℂ))) *
                  star (partialAmplitude β γ C v pv' y))
              = (Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv k : ℕ) : ℂ)) *
                  star (Complex.exp (-I * ∑ k : Fin p, (θ k : ℂ) * ((pv' k : ℕ) : ℂ)))) *
                (partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)) := by ring
            _ = _ := by rw [hexp]
        rw [Finset.sum_congr rfl hy, Finset.sum_comm]
        refine Finset.sum_congr rfl fun pv _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pv' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ m ∈ latticeBox p (vMax v),
          latticeCoeff β γ C v m * ∏ k : Fin p, Complex.exp (-I * (m k : ℂ) * (θ k : ℂ)) := by
        symm
        unfold latticeCoeff
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pv _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pv' _ ↦ ?_
        set d : Fin p → ℤ := fun k ↦ (pv k : ℤ) - (pv' k : ℤ)
        have hd_mem : d ∈ latticeBox p (vMax v) := sub_profiles_mem_latticeBox pv pv'
        have hterm : ∀ m : Fin p → ℤ,
            (if d = m then
              ∑ y ∈ feasibleSet v,
                partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)
            else 0) * ∏ k : Fin p, Complex.exp (-I * (m k : ℂ) * (θ k : ℂ)) =
            if d = m then
              (∏ k : Fin p, Complex.exp (-I * (m k : ℂ) * (θ k : ℂ))) *
                ∑ y ∈ feasibleSet v,
                  partialAmplitude β γ C v pv y * star (partialAmplitude β γ C v pv' y)
            else 0 := by
          intro m
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_ite_eq]
        simp [hd_mem, d]

/-- **Theorem 1 (`thm:main`, expansion)**: `F(λ) = ∑_{ω ∈ Ω} A_ω exp (-I * ω * λ)`. -/
theorem feasibleFraction_eq_trigSum {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    (feasibleFraction β γ C v lam : ℂ) =
      trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v) lam := by
  classical
  rw [feasibleFraction_eq_torusFeasibleFractionRaw, torusFeasibleFractionRaw_eq_sum, trigSum_eq_sum]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := latticeBox p (vMax v))
    (t := freqLattice γ (vMax v))
    (g := fun m : Fin p → ℤ ↦ ∑ k : Fin p, γ k * (m k : ℝ))
    (fun m hm ↦ Finset.mem_image_of_mem _ hm)
    (fun m ↦ latticeCoeff β γ C v m *
      ∏ k : Fin p, Complex.exp (-I * (m k : ℂ) * ((γ k * lam : ℝ) : ℂ)))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [resonanceCoeff_eq_sum_latticeCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hω : ∑ k : Fin p, γ k * (m k : ℝ) = ω := (Finset.mem_filter.mp hm).2
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  have hωC : (ω : ℂ) = ∑ k : Fin p, (γ k : ℂ) * (m k : ℂ) := by
    rw [← hω]; push_cast; rfl
  rw [hωC, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- `F(λ)` packaged as a finitely supported trigonometric polynomial `ℝ →₀ ℂ` (Definition 4). -/
noncomputable def resonanceTrigPoly {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) : ℝ →₀ ℂ :=
  Finsupp.onFinset (freqLattice γ (vMax v))
    (fun ω ↦ if ω ∈ freqLattice γ (vMax v) then resonanceCoeff β γ C v ω else 0)
    (fun ω hω ↦ by by_contra h; exact hω (by simp [h]))

theorem resonanceTrigPoly_support_subset {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) :
    (resonanceTrigPoly β γ C v).support ⊆ freqLattice γ (vMax v) :=
  Finsupp.support_onFinset_subset

theorem resonanceTrigPoly_apply {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (ω : ℝ) :
    resonanceTrigPoly β γ C v ω =
      if ω ∈ freqLattice γ (vMax v) then resonanceCoeff β γ C v ω else 0 := by rfl

theorem feasibleFraction_eq_trigPolyEval {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    (feasibleFraction β γ C v lam : ℂ) = trigPolyEval (resonanceTrigPoly β γ C v) lam := by
  rw [feasibleFraction_eq_trigSum, trigPolyEval_eq_trigSum, trigSum_eq_sum, trigSum_eq_sum]
  symm
  refine Finset.sum_subset (resonanceTrigPoly_support_subset β γ C v) ?_ |>.trans ?_
  · intro ω _ hnot
    have h0 : resonanceTrigPoly β γ C v ω = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0]
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp [resonanceTrigPoly_apply, hω]

/-- **Theorem 1 (`thm:main`, λ-Resonance Theorem)**: For any depth `p`, any angles `(β, γ)`,
any objective `C`, and any integer-valued violation count `v`, `F(λ)` is a finite real
trigonometric polynomial with frequency set `Ω = freqLattice γ (vMax v)`, Hermitian coefficients
`A_{-ω} = A_ω^*`, and range `F(λ) ∈ [0, 1]`. -/
theorem lambda_resonance_theorem {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) :
    (∀ lam : ℝ, (feasibleFraction β γ C v lam : ℂ) =
      ∑ ω ∈ freqLattice γ (vMax v),
        resonanceCoeff β γ C v ω * Complex.exp (-I * (ω : ℂ) * (lam : ℂ))) ∧
    (∀ ω : ℝ, resonanceCoeff β γ C v (-ω) = star (resonanceCoeff β γ C v ω)) ∧
    (∀ lam : ℝ, feasibleFraction β γ C v lam ∈ Set.Icc 0 1) :=
  ⟨fun lam ↦ (feasibleFraction_eq_trigSum β γ C v lam).trans (trigSum_eq_sum _ _ _),
   resonanceCoeff_neg β γ C v,
   feasibleFraction_mem_Icc β γ C v⟩

/-! ### Section 3.3: Coefficient structure (Proposition 1) -/

/-- **Proposition 1 (`prop:coeff`, general frequency-indexed form)**: For every `(β, γ, C, v)`:
(i) `A_0` is real and equals the Bohr mean `lim_{T → ∞} (2T)⁻¹ ∫_{-T}^{T} F(λ) dλ`;
(ii) `‖A_ω‖ ≤ A_0.re` for every `ω : ℝ`;
(iii) `A_0.re ≤ 1`. -/
theorem coeff_structure {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) :
    (resonanceCoeff β γ C v 0).im = 0 ∧
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam)
      atTop (𝓝 (resonanceCoeff β γ C v 0).re) ∧
    (∀ ω : ℝ, ‖resonanceCoeff β γ C v ω‖ ≤ (resonanceCoeff β γ C v 0).re) ∧
    (resonanceCoeff β γ C v 0).re ≤ 1 := by
  have hA0_im : (resonanceCoeff β γ C v 0).im = 0 := by
    have h := resonanceCoeff_neg β γ C v 0
    rw [neg_zero] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hbohr : ∀ ω : ℝ,
      Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) *
          ∫ lam : ℝ in (-T)..T,
            (feasibleFraction β γ C v lam : ℂ) * Complex.exp (I * (ω : ℂ) * (lam : ℂ)))
        atTop (𝓝 (if ω ∈ freqLattice γ (vMax v) then resonanceCoeff β γ C v ω else 0)) := by
    intro ω
    have h := bohrMean_trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v) ω
    simpa only [← feasibleFraction_eq_trigSum] using h
  have hbohr0_C : Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) *
      ∫ lam : ℝ in (-T)..T, (feasibleFraction β γ C v lam : ℂ))
      atTop (𝓝 (resonanceCoeff β γ C v 0)) := by
    have h := hbohr 0
    simpa [zero_mem_freqLattice] using h
  have hbohr0 : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ *
      ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam)
      atTop (𝓝 (resonanceCoeff β γ C v 0).re) := by
    have hre := (Complex.continuous_re.tendsto _).comp hbohr0_C
    refine hre.congr fun T ↦ ?_
    change (((2 * T)⁻¹ : ℂ) * ∫ lam : ℝ in (-T)..T, (feasibleFraction β γ C v lam : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal]
    have hcast :
        (((2 * T)⁻¹ : ℂ) * ((∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam : ℝ) : ℂ)) =
        (((2 * T)⁻¹ * ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hA0_nonneg : 0 ≤ (resonanceCoeff β γ C v 0).re := by
    refine ge_of_tendsto hbohr0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hint_nn : 0 ≤ ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam :=
      intervalIntegral.integral_nonneg (by linarith) fun lam _ ↦ feasibleFraction_nonneg β γ C v lam
    positivity
  have hA0_le_one : (resonanceCoeff β γ C v 0).re ≤ 1 := by
    refine le_of_tendsto hbohr0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hcont : Continuous (fun lam : ℝ ↦ feasibleFraction β γ C v lam) := by
      have hC : Continuous (fun lam : ℝ ↦ (feasibleFraction β γ C v lam : ℂ)) := by
        simp_rw [feasibleFraction_eq_trigSum]
        exact (differentiable_trigSum _ _).continuous.comp Complex.continuous_ofReal
      exact (Complex.continuous_re.comp hC).congr fun lam ↦ by simp
    have hle : ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam ≤ ∫ _ : ℝ in (-T)..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun lam _ ↦ feasibleFraction_le_one β γ C v lam
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    have h2T : 0 < 2 * T := by positivity
    calc (2 * T)⁻¹ * ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam
        ≤ (2 * T)⁻¹ * (T - -T) := by gcongr
      _ = 1 := by field_simp [hT.ne']; ring
  have hcoeff_le : ∀ ω : ℝ, ‖resonanceCoeff β γ C v ω‖ ≤ (resonanceCoeff β γ C v 0).re := by
    intro ω
    by_cases hω : ω ∈ freqLattice γ (vMax v)
    · have hnorm_lim := (hbohr ω).norm
      simp only [hω, ↓reduceIte] at hnorm_lim
      refine le_of_tendsto_of_tendsto hnorm_lim hbohr0 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT]
      have hle_int : ‖∫ lam : ℝ in (-T)..T,
            (feasibleFraction β γ C v lam : ℂ) * Complex.exp (I * (ω : ℂ) * (lam : ℂ))‖ ≤
          ∫ lam : ℝ in (-T)..T,
            ‖(feasibleFraction β γ C v lam : ℂ) * Complex.exp (I * (ω : ℂ) * (lam : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have hnorm_eq : (fun lam : ℝ ↦
            ‖(feasibleFraction β γ C v lam : ℂ) * Complex.exp (I * (ω : ℂ) * (lam : ℂ))‖) =
          fun lam : ℝ ↦ feasibleFraction β γ C v lam := by
        ext lam
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (feasibleFraction_nonneg β γ C v lam), Complex.norm_exp]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hnorm_eq] at hle_int
      gcongr
    · have hzero : resonanceCoeff β γ C v ω = 0 := by
        rw [resonanceCoeff_eq_sum_latticeCoeff]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        exfalso
        rw [Finset.mem_filter] at hm
        exact hω (Finset.mem_image.mpr ⟨m, hm.1, hm.2⟩)
      rw [hzero, norm_zero]
      exact hA0_nonneg
  exact ⟨hA0_im, hbohr0, hcoeff_le, hA0_le_one⟩

/-- When the frequencies `{γ · m}` are pairwise distinct over `latticeBox p (vMax v)`, every
lattice-indexed coefficient `A_m` coincides with `A_{γ · m}` (Proposition 1, `prop:coeff`). -/
theorem latticeCoeff_eq_resonanceCoeff_of_injOn {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ)
    (hinj : Set.InjOn (fun m : Fin p → ℤ ↦ ∑ k : Fin p, γ k * (m k : ℝ))
      (latticeBox p (vMax v) : Set (Fin p → ℤ)))
    {m : Fin p → ℤ} (hm : m ∈ latticeBox p (vMax v)) :
    latticeCoeff β γ C v m = resonanceCoeff β γ C v (∑ k : Fin p, γ k * (m k : ℝ)) := by
  rw [resonanceCoeff_eq_sum_latticeCoeff]
  have hfilt : (latticeBox p (vMax v)).filter
      (fun m' ↦ ∑ k : Fin p, γ k * (m' k : ℝ) = ∑ k : Fin p, γ k * (m k : ℝ)) = {m} := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm', heq⟩
      exact hinj hm' hm heq
    · rintro rfl
      exact ⟨hm, rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- **Proposition 1 (`prop:coeff`, lattice-indexed form under distinct frequencies)**:
Assuming `m ↦ γ · m` is injective on `{-v_max, ..., v_max}^p`, `A_0` is real and equals the Bohr
mean of `F`, `‖A_m‖ ≤ A_0.re` for every `m` in the lattice box, and `A_0.re ≤ 1`. -/
theorem coeff_structure_lattice {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ)
    (hinj : Set.InjOn (fun m : Fin p → ℤ ↦ ∑ k : Fin p, γ k * (m k : ℝ))
      (latticeBox p (vMax v) : Set (Fin p → ℤ))) :
    (latticeCoeff β γ C v 0).im = 0 ∧
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ lam : ℝ in (-T)..T, feasibleFraction β γ C v lam)
      atTop (𝓝 (latticeCoeff β γ C v 0).re) ∧
    (∀ m ∈ latticeBox p (vMax v), ‖latticeCoeff β γ C v m‖ ≤ (latticeCoeff β γ C v 0).re) ∧
    (latticeCoeff β γ C v 0).re ≤ 1 := by
  have h0 : latticeCoeff β γ C v 0 = resonanceCoeff β γ C v 0 := by
    have hz := latticeCoeff_eq_resonanceCoeff_of_injOn β γ C v hinj
      (zero_mem_latticeBox p (vMax v))
    simpa using hz
  obtain ⟨him, hlim, hle, h1⟩ := coeff_structure β γ C v
  rw [h0]
  refine ⟨him, hlim, fun m hm ↦ ?_, h1⟩
  rw [latticeCoeff_eq_resonanceCoeff_of_injOn β γ C v hinj hm]
  exact hle _

/-! ### Section 3.4: The torus picture (Lemma 4) -/

/-- Torus lift `G : (Fin p → AddCircle (2 * π)) → ℝ` given by the finite Fourier series with
coefficients `latticeCoeff β γ C v m` supported on `{-v_max, ..., v_max}^p` (Lemma 4). -/
noncomputable def torusFeasibleFraction {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (τ : Fin p → AddCircle (2 * Real.pi)) : ℝ :=
  (∑ m ∈ latticeBox p (vMax v),
    latticeCoeff β γ C v m * ∏ k : Fin p, fourier (T := 2 * Real.pi) (-m k) (τ k)).re

private lemma fourier_two_pi_neg (m : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) (-m) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (-I * (m : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

theorem torusFeasibleFraction_coe {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) :
    torusFeasibleFraction β γ C v (fun k ↦ (θ k : AddCircle (2 * Real.pi))) =
      torusFeasibleFractionRaw β γ C v θ := by
  unfold torusFeasibleFraction
  have hsum : ∑ m ∈ latticeBox p (vMax v),
      latticeCoeff β γ C v m *
        ∏ k : Fin p, fourier (T := 2 * Real.pi) (-m k) (θ k : AddCircle (2 * Real.pi)) =
      (torusFeasibleFractionRaw β γ C v θ : ℂ) := by
    rw [torusFeasibleFractionRaw_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ fourier_two_pi_neg (m k) (θ k)
  rw [hsum, Complex.ofReal_re]

/-- **Lemma 4 (`lem:torus`, Torus representation)**: `G : (Fin p → AddCircle (2π)) → ℝ` takes
values in `[0, 1]`, is given by a finite Fourier series with integer frequencies `|m_k| ≤ v_max`,
and satisfies `F(λ) = G(γ_1 λ mod 2π, ..., γ_p λ mod 2π)`. -/
theorem torus_representation {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) :
    (∀ τ : Fin p → AddCircle (2 * Real.pi),
      torusFeasibleFraction β γ C v τ ∈ Set.Icc 0 1) ∧
    (∀ τ : Fin p → AddCircle (2 * Real.pi),
      (torusFeasibleFraction β γ C v τ : ℂ) =
        ∑ m ∈ latticeBox p (vMax v),
          latticeCoeff β γ C v m *
            ∏ k : Fin p, fourier (T := 2 * Real.pi) (-m k) (τ k)) ∧
    (∀ lam : ℝ,
      feasibleFraction β γ C v lam =
        torusFeasibleFraction β γ C v (fun k ↦ ((γ k * lam : ℝ) : AddCircle (2 * Real.pi)))) := by
  have hlift : ∀ τ : Fin p → AddCircle (2 * Real.pi),
      ∃ θ : Fin p → ℝ, ∀ k : Fin p, (θ k : AddCircle (2 * Real.pi)) = τ k := fun τ ↦
    ⟨fun k ↦ (Quotient.exists_rep (τ k)).choose,
     fun k ↦ (Quotient.exists_rep (τ k)).choose_spec⟩
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    obtain ⟨θ, hθ⟩ := hlift τ
    have heq : τ = fun k ↦ (θ k : AddCircle (2 * Real.pi)) := funext fun k ↦ (hθ k).symm
    rw [heq, torusFeasibleFraction_coe]
    exact torusFeasibleFractionRaw_mem_Icc β γ C v θ
  · intro τ
    obtain ⟨θ, hθ⟩ := hlift τ
    have heq : τ = fun k ↦ (θ k : AddCircle (2 * Real.pi)) := funext fun k ↦ (hθ k).symm
    rw [heq, torusFeasibleFraction_coe, torusFeasibleFractionRaw_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ (fourier_two_pi_neg (m k) (θ k)).symm
  · intro lam
    rw [torusFeasibleFraction_coe, feasibleFraction_eq_torusFeasibleFractionRaw]

end Papers.arxiv_2607_09927
