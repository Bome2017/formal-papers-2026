module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.WittAlgebra

import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Kaplansky–Santharoubane Ray Normal Forms and Root-Free Classification

Helper module supporting `Papers.arxiv_2607_08389.KaplanskySantharoubane` for Theorem
`\ref{isom-rep}` (Section 3.1 of Lu–Hong, "On $q$-pre-Lie algebras", `arXiv:2607.08389v3`).
Defines `IsIndecWittCoeffs`, `rescaleCoeff`, `MatchesStandard`, establishes symmetries,
small-index reconstruction, the `sl₂`-product formula, ray normal forms, and the root-free case.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule

section AbstractCoeffs

/-- Structure constants `c : ℤ → ℤ → ℂ` of an indecomposable weight representation of
`WittAlgebra ℂ` with weights `lam + i` (`i ∈ ℤ`). -/
structure IsIndecWittCoeffs (lam : ℂ) (c : ℤ → ℤ → ℂ) : Prop where
  c0 : ∀ i : ℤ, c 0 i = lam + (i : ℂ)
  lie : ∀ m n i : ℤ,
    c n i * c m (n + i) - c m i * c n (m + i) = ((n - m : ℤ) : ℂ) * c (m + n) i
  not_split : ∀ S : Set ℤ, S.Nonempty → Sᶜ.Nonempty →
    ¬ ((∀ m i : ℤ, i ∈ S → m + i ∉ S → c m i = 0) ∧
       (∀ m i : ℤ, i ∉ S → m + i ∈ S → c m i = 0))

/-- Rescaled structure constants `(u i / u (m + i)) * c m i`. -/
def rescaleCoeff (u : ℤ → ℂ) (c : ℤ → ℤ → ℂ) (m i : ℤ) : ℂ :=
  (u i / u (m + i)) * c m i

/-- Defining formula for `rescaleCoeff`. -/
theorem rescaleCoeff_def (u : ℤ → ℂ) (c : ℤ → ℤ → ℂ) (m i : ℤ) :
    rescaleCoeff u c m i = (u i / u (m + i)) * c m i := by
  unfold rescaleCoeff
  rfl

/-- Target predicate: after an index shift `k` and nonzero diagonal rescaling `u`, the structure
constants match `WittVAlpha ℂ α`, `WittVBeta ℂ β`, or `WittVAlphaBeta ℂ α β`. -/
@[expose]
def MatchesStandard (c : ℤ → ℤ → ℂ) : Prop :=
  ∃ (k : ℤ) (u : ℤ → ℂ), (∀ i : ℤ, u i ≠ 0) ∧
    ((∃ α : ℂ, ∀ m i : ℤ,
        rescaleCoeff u (fun m j ↦ c m (j + k)) m i =
          if i = 0 then (m : ℂ) * (α + (m : ℂ)) else ((m + i : ℤ) : ℂ)) ∨
     (∃ β : ℂ, ∀ m i : ℤ,
        rescaleCoeff u (fun m j ↦ c m (j + k)) m i =
          if m + i = 0 then -(m : ℂ) * (β + (m : ℂ)) else (i : ℂ)) ∨
     (∃ α β : ℂ, ∀ m i : ℤ,
        rescaleCoeff u (fun m j ↦ c m (j + k)) m i = α + (i : ℂ) + (m : ℂ) * β))

/-- Cancels a nonzero factor from `a * (b - c) = 0`. -/
theorem eq_of_mul_sub_eq_zero {a b c : ℂ} (ha : a ≠ 0) (h : a * (b - c) = 0) : b = c :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

/-- Diagonal rescaling preserves the adjacent-step product `c 1 i * c (-1) (i + 1)`. -/
theorem rescaleCoeff_prod {u : ℤ → ℂ} (hu : ∀ i, u i ≠ 0) (c : ℤ → ℤ → ℂ) (i : ℤ) :
    rescaleCoeff u c 1 i * rescaleCoeff u c (-1) (i + 1) = c 1 i * c (-1) (i + 1) := by
  simp only [rescaleCoeff, show (1 : ℤ) + i = i + 1 by omega, show (-1 : ℤ) + (i + 1) = i by omega]
  field_simp [hu i, hu (i + 1)]

/-- Diagonal rescaling fixes `c m i` whenever `u i = u (m + i)`. -/
theorem rescaleCoeff_eq_of_eq {u : ℤ → ℂ} (hu : ∀ i, u i ≠ 0) (c : ℤ → ℤ → ℂ) {m i : ℤ}
    (h : u i = u (m + i)) : rescaleCoeff u c m i = c m i := by
  simp [rescaleCoeff, h, div_self (hu (m + i))]

/-- Upward integer induction from `a` to `b`. -/
theorem prop_up {P : ℤ → Prop} {a b : ℤ} (ha : P a)
    (hstep : ∀ i, a ≤ i → i < b → P i → P (i + 1)) (hab : a ≤ b) : P b := by
  have h : ∀ n : ℕ, a + (n : ℤ) ≤ b → P (a + (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => intro _; simpa using ha
    | succ n ih =>
      intro hle; rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega]
      exact hstep _ (by omega) (by omega) (ih (by omega))
  rw [show b = a + ((b - a).toNat : ℤ) by omega]; exact h (b - a).toNat (by omega)

/-- Downward integer induction from `b` to `a`. -/
theorem prop_down {P : ℤ → Prop} {a b : ℤ} (hb : P b)
    (hstep : ∀ i, a < i → i ≤ b → P i → P (i - 1)) (hab : a ≤ b) : P a := by
  simpa using prop_up (P := fun j ↦ P (-j)) (a := -b) (b := -a) (by simpa using hb)
    (fun j h1 h2 hj ↦ by
      rw [show -(j + 1) = -j - 1 by omega]; exact hstep (-j) (by omega) (by omega) hj) (by omega)

/-- Specialization of the Witt Lie relation to `(m, n) = (-1, 2)`. -/
theorem IsIndecWittCoeffs.lie_m1_2 {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (i : ℤ) :
    c 2 i * c (-1) (i + 2) - c (-1) i * c 2 (i - 1) = 3 * c 1 i := by
  have h := hc.lie (-1) 2 i
  rw [show (-1 : ℤ) + 2 = 1 by omega, show (2 : ℤ) + i = i + 2 by omega,
    show (-1 : ℤ) + i = i - 1 by omega] at h; push_cast at h; linear_combination h

/-- Specialization of the Witt Lie relation to `(m, n) = (1, -2)`. -/
theorem IsIndecWittCoeffs.lie_1_m2 {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (i : ℤ) :
    c (-2) i * c 1 (i - 2) - c 1 i * c (-2) (i + 1) = -3 * c (-1) i := by
  have h := hc.lie 1 (-2) i
  rw [show (1 : ℤ) + (-2) = -1 by omega, show (-2 : ℤ) + i = i - 2 by omega,
    show (1 : ℤ) + i = i + 1 by omega] at h; push_cast at h; linear_combination h

/-- Specialization of the Witt Lie relation to `(m, n) = (-2, 2)`. -/
theorem IsIndecWittCoeffs.lie_m2_2 {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (i : ℤ) :
    c 2 i * c (-2) (i + 2) - c (-2) i * c 2 (i - 2) = 4 * (lam + (i : ℂ)) := by
  have h := hc.lie (-2) 2 i
  rw [show (-2 : ℤ) + 2 = 0 by omega, hc.c0 i, show (2 : ℤ) + i = i + 2 by omega,
    show (-2 : ℤ) + i = i - 2 by omega] at h; push_cast at h; linear_combination h

/-- Nonzero diagonal rescaling preserves `IsIndecWittCoeffs`. -/
theorem IsIndecWittCoeffs.rescale {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) {u : ℤ → ℂ} (hu : ∀ i : ℤ, u i ≠ 0) :
    IsIndecWittCoeffs lam (rescaleCoeff u c) where
  c0 i := by simp [rescaleCoeff, div_self (hu i), hc.c0 i]
  lie m n i := by
    simp only [rescaleCoeff]; have h4 := hc.lie m n i
    rw [show m + (n + i) = m + n + i by omega, show n + (m + i) = m + n + i by omega]
    field_simp [hu (m + n + i), hu (n + i), hu (m + i)]; linear_combination u i * h4
  not_split S hS hSc h := hc.not_split S hS hSc
    ⟨fun m i hi hmi ↦ (mul_eq_zero.mp (h.1 m i hi hmi)).resolve_left
       (div_ne_zero (hu i) (hu (m + i))),
     fun m i hi hmi ↦ (mul_eq_zero.mp (h.2 m i hi hmi)).resolve_left
       (div_ne_zero (hu i) (hu (m + i)))⟩

/-- Index translation shifts the base weight and preserves `IsIndecWittCoeffs`. -/
theorem IsIndecWittCoeffs.shift {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (k : ℤ) :
    IsIndecWittCoeffs (lam + (k : ℂ)) (fun m i ↦ c m (i + k)) where
  c0 i := by rw [hc.c0 (i + k)]; push_cast; ring
  lie m n i := by
    have h := hc.lie m n (i + k)
    rwa [show n + (i + k) = n + i + k by omega, show m + (i + k) = m + i + k by omega] at h
  not_split S hS hSc h := hc.not_split ((· - k) ⁻¹' S)
    (let ⟨i, hi⟩ := hS; ⟨i + k, by simp [hi]⟩) (let ⟨i, hi⟩ := hSc; ⟨i + k, by simpa using hi⟩)
    ⟨fun m i hi hmi ↦ by
       simpa [sub_add_cancel] using
         h.1 m (i - k) hi (by simpa [show m + (i - k) = m + i - k by omega] using hmi),
     fun m i hi hmi ↦ by
       simpa [sub_add_cancel] using
         h.2 m (i - k) hi (by simpa [show m + (i - k) = m + i - k by omega] using hmi)⟩

/-- Index negation (`W_m ↦ -W_{-m}`) preserves `IsIndecWittCoeffs`. -/
theorem IsIndecWittCoeffs.flip {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) :
    IsIndecWittCoeffs (-lam) (fun m i ↦ -c (-m) (-i)) where
  c0 i := by rw [neg_zero, hc.c0 (-i)]; push_cast; ring
  lie m n i := by
    have h := hc.lie (-m) (-n) (-i)
    rw [show -n + -i = -(n + i) by omega, show -m + -i = -(m + i) by omega,
      show -m + -n = -(m + n) by omega] at h; push_cast at h ⊢; linear_combination h
  not_split S hS hSc h := hc.not_split (Neg.neg ⁻¹' S)
    (let ⟨i, hi⟩ := hS; ⟨-i, by simp [hi]⟩) (let ⟨i, hi⟩ := hSc; ⟨-i, by simpa using hi⟩)
    ⟨fun m i hi hmi ↦ by
       simpa using h.1 (-m) (-i) hi (by simpa [show -m + -i = -(m + i) by omega] using hmi),
     fun m i hi hmi ↦ by
       simpa using h.2 (-m) (-i) hi (by simpa [show -m + -i = -(m + i) by omega] using hmi)⟩

/-- Contragredient dualizing preserves `IsIndecWittCoeffs`. -/
theorem IsIndecWittCoeffs.dual {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) :
    IsIndecWittCoeffs (-lam) (fun m i ↦ -c m (-m - i)) where
  c0 i := by rw [neg_zero, zero_sub, hc.c0 (-i)]; push_cast; ring
  lie m n i := by
    have h := hc.lie m n (-m - n - i)
    rw [show n + (-m - n - i) = -m - i by omega, show m + (-m - n - i) = -n - i by omega] at h
    rw [show -m - (n + i) = -m - n - i by omega, show -n - (m + i) = -m - n - i by omega,
      show -(m + n) - i = -m - n - i by omega]; linear_combination -h
  not_split S hS hSc h := hc.not_split (Neg.neg ⁻¹' S)
    (let ⟨i, hi⟩ := hS; ⟨-i, by simp [hi]⟩) (let ⟨i, hi⟩ := hSc; ⟨-i, by simpa using hi⟩)
    ⟨fun m i hi hmi ↦ neg_eq_zero.mp (by
       have h0 := h.2 m (-(m + i)) hmi (by simpa [show m + -(m + i) = -i by omega] using hi)
       rwa [show -m - -(m + i) = i by omega] at h0),
     fun m i hi hmi ↦ neg_eq_zero.mp (by
       have h0 := h.1 m (-(m + i)) hmi (by simpa [show m + -(m + i) = -i by omega] using hi)
       rwa [show -m - -(m + i) = i by omega] at h0)⟩

/-- `MatchesStandard` descends along nonzero diagonal rescalings. -/
theorem MatchesStandard.of_rescale {c : ℤ → ℤ → ℂ} {u : ℤ → ℂ} (hu : ∀ i, u i ≠ 0)
    (h : MatchesStandard (rescaleCoeff u c)) : MatchesStandard c := by
  rcases h with ⟨k, v, hv, hstd⟩
  refine ⟨k, fun i ↦ v i * u (i + k), fun i ↦ mul_ne_zero (hv i) (hu (i + k)), ?_⟩
  have hrew : ∀ m i : ℤ, rescaleCoeff (fun j ↦ v j * u (j + k)) (fun m j ↦ c m (j + k)) m i =
      rescaleCoeff v (fun m j ↦ rescaleCoeff u c m (j + k)) m i := fun m i ↦ by
    simp only [rescaleCoeff, show m + i + k = m + (i + k) by omega]
    field_simp [hv (m + i), hu (m + (i + k))]
  simpa only [hrew] using hstd

/-- `MatchesStandard` descends along index shifts. -/
theorem MatchesStandard.of_shift {c : ℤ → ℤ → ℂ} (k₀ : ℤ)
    (h : MatchesStandard (fun m i ↦ c m (i + k₀))) : MatchesStandard c := by
  rcases h with ⟨k, u, hu, hstd⟩
  exact ⟨k + k₀, u, hu, by
    simpa only [show ∀ m i : ℤ, rescaleCoeff u (fun m j ↦ c m (j + (k + k₀))) m i =
      rescaleCoeff u (fun m j ↦ c m (j + k + k₀)) m i from
      fun m i ↦ by simp only [rescaleCoeff, add_assoc]] using hstd⟩

/-- `MatchesStandard` descends along contragredient duality. -/
theorem MatchesStandard.of_dual {c : ℤ → ℤ → ℂ}
    (h : MatchesStandard (fun m i ↦ -c m (-m - i))) : MatchesStandard c := by
  rcases h with ⟨k, u, hu, hstd⟩
  have hrew : ∀ m i : ℤ, rescaleCoeff (fun j ↦ (u (-j))⁻¹) (fun m j ↦ c m (j + -k)) m i =
      -rescaleCoeff u (fun m j ↦ -c m (-m - (j + k))) m (-(m + i)) := fun m i ↦ by
    simp only [rescaleCoeff, show m + -(m + i) = -i by omega,
      show -m - (-(m + i) + k) = i + -k by omega]; field_simp [hu (-i), hu (-(m + i))]
  refine ⟨-k, fun i ↦ (u (-i))⁻¹, fun i ↦ inv_ne_zero (hu (-i)), ?_⟩
  rcases hstd with ⟨α, hα⟩ | ⟨β, hβ⟩ | ⟨α, β, hαβ⟩
  · refine Or.inr (Or.inl ⟨α, fun m i ↦ ?_⟩)
    rw [hrew m i, hα m (-(m + i))]
    by_cases hmi : m + i = 0 <;> simp only [hmi, neg_zero, neg_eq_zero, ↓reduceIte] <;>
      push_cast <;> ring
  · refine Or.inl ⟨β, fun m i ↦ ?_⟩
    rw [hrew m i, hβ m (-(m + i)), show m + -(m + i) = -i by omega]
    by_cases hi : i = 0 <;> simp only [hi, neg_zero, neg_eq_zero, ↓reduceIte] <;>
      push_cast <;> ring
  · exact Or.inr (Or.inr ⟨-α, 1 - β, fun m i ↦ by
      rw [hrew m i, hαβ m (-(m + i))]; push_cast; ring⟩)

/-- `MatchesStandard` descends along index negation. -/
theorem MatchesStandard.of_flip {c : ℤ → ℤ → ℂ}
    (h : MatchesStandard (fun m i ↦ -c (-m) (-i))) : MatchesStandard c := by
  have halpha : ∀ {c₀ : ℤ → ℤ → ℂ} {k : ℤ} {u : ℤ → ℂ}, (∀ i, u i ≠ 0) →
      (∃ α : ℂ, ∀ m i : ℤ, rescaleCoeff u (fun m j ↦ -c₀ (-m) (-(j + k))) m i =
        if i = 0 then (m : ℂ) * (α + (m : ℂ)) else ((m + i : ℤ) : ℂ)) →
      MatchesStandard c₀ := by
    intro c₀ k u hu ⟨α, hα⟩
    let v : ℤ → ℂ := fun i ↦ if i = 0 then -u 0 else u (-i)
    refine ⟨-k, v, fun i ↦ by
      dsimp [v]; split_ifs <;> [exact neg_ne_zero.mpr (hu 0); exact hu (-i)],
      Or.inl ⟨-α, fun m i ↦ ?_⟩⟩
    have h0 := hα (-m) (-i)
    simp only [rescaleCoeff, show -m + -i = -(m + i) by omega, neg_neg,
      show -(-i + k) = i + -k by omega] at h0
    by_cases hi : i = 0
    · subst hi; simp only [rescaleCoeff, zero_add, add_zero, ↓reduceIte] at h0 ⊢
      by_cases hm : m = 0
      · subst hm; simp [div_self (hu 0)] at h0; simp [h0]
      · simp only [v, ↓reduceIte, hm, neg_div, neg_mul]
        rw [show -(u 0 / u (-m) * c₀ m (-k)) = (-m : ℂ) * (α + (-m : ℂ)) by simpa using h0]; ring
    · simp only [rescaleCoeff, hi, ↓reduceIte, neg_eq_zero] at h0 ⊢
      by_cases hmi : m + i = 0
      · have hc0 : c₀ m (i + -k) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by
          simpa [show -(m + i) = 0 by omega] using h0))).resolve_left
            (div_ne_zero (hu (-i)) (hu (-(m + i))))
        rw [hc0, mul_zero, hmi, Int.cast_zero]
      · simp only [v, hi, hmi, ↓reduceIte]
        rw [neg_eq_iff_eq_neg.mp (show -(u (-i) / u (-(m + i)) * c₀ m (i + -k)) =
          ((-m + -i : ℤ) : ℂ) by push_cast at h0 ⊢; linear_combination h0)]; push_cast; ring
  rcases h with ⟨k, u, hu, hα | ⟨β, hβ⟩ | ⟨α, β, hαβ⟩⟩
  · exact halpha hu hα
  · apply MatchesStandard.of_dual
    refine halpha (c₀ := fun m i ↦ -c m (-m - i)) (k := -k) (u := fun i ↦ (u (-i))⁻¹)
      (fun i ↦ inv_ne_zero (hu (-i))) ⟨β, fun m i ↦ ?_⟩
    have h0 := hβ m (-(m + i))
    simp only [rescaleCoeff, neg_neg, show m + -(m + i) = -i by omega,
      show m - -(i + -k) = m + i - k by omega, show -(-(m + i) + k) = m + i - k by omega] at h0 ⊢
    rw [show (u (-i))⁻¹ / (u (-(m + i)))⁻¹ * c (-m) (m + i - k) =
      -(u (-(m + i)) / u (-i) * -c (-m) (m + i - k)) by field_simp [hu (-i), hu (-(m + i))], h0]
    by_cases hi : i = 0 <;> simp only [hi, neg_zero, neg_eq_zero, ↓reduceIte] <;> push_cast <;> ring
  · refine ⟨-k, fun i ↦ u (-i), fun i ↦ hu (-i), Or.inr (Or.inr ⟨-α, β, fun m i ↦ ?_⟩)⟩
    have h0 := hαβ (-m) (-i)
    simp only [rescaleCoeff, show -m + -i = -(m + i) by omega, neg_neg,
      show -(-i + k) = i + -k by omega] at h0 ⊢
    rw [neg_eq_iff_eq_neg.mp (show -(u (-i) / u (-(m + i)) * c m (i + -k)) =
      α + ((-i : ℤ) : ℂ) + ((-m : ℤ) : ℂ) * β by simpa using h0)]; push_cast; ring

private lemma flip_lie_rel {d : ℤ → ℤ → ℂ}
    (hd : ∀ m n i, d n i * d m (n + i) - d m i * d n (m + i) = ((n - m : ℤ) : ℂ) * d (m + n) i) :
    ∀ m n i, (-d (-n) (-i)) * (-d (-m) (-(n + i))) - (-d (-m) (-i)) * (-d (-n) (-(m + i))) =
      ((n - m : ℤ) : ℂ) * (-d (-(m + n)) (-i)) := fun m n i ↦ by
  have h := hd (-m) (-n) (-i)
  rw [show -n + -i = -(n + i) by omega, show -m + -i = -(m + i) by omega,
    show -m + -n = -(m + n) by omega] at h; push_cast at h ⊢; linear_combination h

private lemma coeff_eq_of_small {c₁ c₂ : ℤ → ℤ → ℂ}
    (h1 : ∀ m n i : ℤ,
      c₁ n i * c₁ m (n + i) - c₁ m i * c₁ n (m + i) = ((n - m : ℤ) : ℂ) * c₁ (m + n) i)
    (h2 : ∀ m n i : ℤ,
      c₂ n i * c₂ m (n + i) - c₂ m i * c₂ n (m + i) = ((n - m : ℤ) : ℂ) * c₂ (m + n) i)
    (hm2 : ∀ i, c₁ (-2) i = c₂ (-2) i) (hm1 : ∀ i, c₁ (-1) i = c₂ (-1) i)
    (h0 : ∀ i, c₁ 0 i = c₂ 0 i) (hp1 : ∀ i, c₁ 1 i = c₂ 1 i)
    (hp2 : ∀ i, c₁ 2 i = c₂ 2 i) : ∀ m i : ℤ, c₁ m i = c₂ m i := by
  have hpos : ∀ {d₁ d₂ : ℤ → ℤ → ℂ},
      (∀ m n i, d₁ n i * d₁ m (n + i) - d₁ m i * d₁ n (m + i) = ((n - m : ℤ) : ℂ) * d₁ (m + n) i) →
      (∀ m n i, d₂ n i * d₂ m (n + i) - d₂ m i * d₂ n (m + i) = ((n - m : ℤ) : ℂ) * d₂ (m + n) i) →
      (∀ i, d₁ 0 i = d₂ 0 i) → (∀ i, d₁ 1 i = d₂ 1 i) → (∀ i, d₁ 2 i = d₂ 2 i) →
      ∀ n : ℕ, ∀ i : ℤ, d₁ (n : ℤ) i = d₂ (n : ℤ) i := fun hd1 hd2 d0 d1 d2 n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    match n with
    | 0 => exact d0 | 1 => exact d1 | 2 => exact d2
    | k + 3 =>
      intro i; have e1 := hd1 1 ((k + 2 : ℕ) : ℤ) i; have e2 := hd2 1 ((k + 2 : ℕ) : ℤ) i
      rw [show (1 : ℤ) + ((k + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) by omega] at e1 e2
      have hih := ih (k + 2) (by omega)
      apply mul_left_cancel₀
        (Int.cast_ne_zero.mpr (by omega) : ((((k + 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) ≠ 0)
      rw [← e1, ← e2, hih i, d1 _, d1 i, hih _]
  intro m i; cases m with
  | ofNat n => exact hpos h1 h2 h0 hp1 hp2 n i
  | negSucc n =>
    simpa [Int.negSucc_eq] using hpos (d₁ := fun m j ↦ -c₁ (-m) (-j))
      (d₂ := fun m j ↦ -c₂ (-m) (-j)) (flip_lie_rel h1) (flip_lie_rel h2)
      (fun j ↦ by simp [h0 (-j)]) (fun j ↦ by simp [hm1 (-j)]) (fun j ↦ by simp [hm2 (-j)])
      (n + 1) (-i)

/-- A subset of `ℤ` closed under shifts `±1, ±2` is closed under all Witt shifts. -/
theorem closed_of_small {c : ℤ → ℤ → ℂ}
    (hclie : ∀ m n i : ℤ,
      c n i * c m (n + i) - c m i * c n (m + i) = ((n - m : ℤ) : ℂ) * c (m + n) i) (S : Set ℤ)
    (hm2 : ∀ i ∈ S, -2 + i ∉ S → c (-2) i = 0) (hm1 : ∀ i ∈ S, -1 + i ∉ S → c (-1) i = 0)
    (hp1 : ∀ i ∈ S, 1 + i ∉ S → c 1 i = 0) (hp2 : ∀ i ∈ S, 2 + i ∉ S → c 2 i = 0) :
    ∀ m i : ℤ, i ∈ S → m + i ∉ S → c m i = 0 := by
  have hpos : ∀ {d : ℤ → ℤ → ℂ} (T : Set ℤ),
      (∀ m n i, d n i * d m (n + i) - d m i * d n (m + i) = ((n - m : ℤ) : ℂ) * d (m + n) i) →
      (∀ i ∈ T, 1 + i ∉ T → d 1 i = 0) → (∀ i ∈ T, 2 + i ∉ T → d 2 i = 0) →
      ∀ n : ℕ, ∀ i : ℤ, i ∈ T → (n : ℤ) + i ∉ T → d (n : ℤ) i = 0 := fun {d} T hd d1 d2 n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    match n with
    | 0 => intro i hi hmi; exact absurd (by simpa using hi) hmi
    | 1 => exact d1 | 2 => exact d2
    | k + 3 =>
      intro i hi hmi; have e := hd 1 ((k + 2 : ℕ) : ℤ) i
      rw [show (1 : ℤ) + ((k + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) by omega] at e
      have hih := ih (k + 2) (by omega)
      have ht1 : d ((k + 2 : ℕ) : ℤ) i * d 1 (((k + 2 : ℕ) : ℤ) + i) = 0 := by
        by_cases h : ((k + 2 : ℕ) : ℤ) + i ∈ T
        · rw [d1 _ h (by rwa [show 1 + (((k + 2 : ℕ) : ℤ) + i) = ((k + 3 : ℕ) : ℤ) + i by omega]),
            mul_zero]
        · rw [hih i hi h, zero_mul]
      have ht2 : d 1 i * d ((k + 2 : ℕ) : ℤ) (1 + i) = 0 := by
        by_cases h : 1 + i ∈ T
        · rw [hih _ h (by rwa [show ((k + 2 : ℕ) : ℤ) + (1 + i) = ((k + 3 : ℕ) : ℤ) + i by omega]),
            mul_zero]
        · rw [d1 i hi h, zero_mul]
      rw [ht1, ht2, sub_self] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (Int.cast_ne_zero.mpr (by omega))
  intro m i hi hmi; cases m with
  | ofNat n => exact hpos S hclie hp1 hp2 n i hi hmi
  | negSucc n =>
    have hidx : -(((n + 1 : ℕ) : ℤ) + -i) = Int.negSucc n + i := by rw [Int.negSucc_eq]; omega
    simpa [Int.negSucc_eq] using hpos (d := fun m j ↦ -c (-m) (-j)) (Neg.neg ⁻¹' S)
      (flip_lie_rel hclie)
      (fun j hj h1j ↦ neg_eq_zero.mpr (hm1 (-j) hj
        (by simpa [show -1 + -j = -(1 + j) by omega] using h1j)))
      (fun j hj h2j ↦ neg_eq_zero.mpr (hm2 (-j) hj
        (by simpa [show -2 + -j = -(2 + j) by omega] using h2j)))
      (n + 1) (-i) (by simpa using hi) (show -(((n + 1 : ℕ) : ℤ) + -i) ∉ S by rwa [hidx])

/-- Matching `WittVAlphaBeta` on `m ∈ {-2, -1, 1, 2}` implies `MatchesStandard`. -/
theorem matchesStandard_of_vAlphaBeta_small {lam : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (β : ℂ)
    (hm2 : ∀ i, c (-2) i = lam + (i : ℂ) + (-2 : ℂ) * β)
    (hm1 : ∀ i, c (-1) i = lam + (i : ℂ) + (-1 : ℂ) * β)
    (hp1 : ∀ i, c 1 i = lam + (i : ℂ) + (1 : ℂ) * β)
    (hp2 : ∀ i, c 2 i = lam + (i : ℂ) + (2 : ℂ) * β) : MatchesStandard c := by
  refine ⟨0, fun _ ↦ 1, fun _ ↦ one_ne_zero, Or.inr (Or.inr ⟨lam, β, fun m i ↦ ?_⟩)⟩
  simp only [rescaleCoeff, div_one, one_mul, add_zero]
  exact coeff_eq_of_small (c₂ := fun m i ↦ lam + (i : ℂ) + (m : ℂ) * β) hc.lie
    (fun m n i ↦ by push_cast; ring) (fun i ↦ by rw [hm2 i]; push_cast; ring)
    (fun i ↦ by rw [hm1 i]; push_cast; ring) (fun i ↦ by simp [hc.c0 i])
    (fun i ↦ by rw [hp1 i]; push_cast; ring) (fun i ↦ by rw [hp2 i]; push_cast; ring) m i

/-- Matching `WittVAlpha` on `m ∈ {-2, -1, 1, 2}` implies `MatchesStandard`. -/
theorem matchesStandard_of_vAlpha_small {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs 0 c) (α : ℂ)
    (hsm : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
      c m i = if i = 0 then (m : ℂ) * (α + (m : ℂ)) else ((m + i : ℤ) : ℂ)) :
    MatchesStandard c := by
  refine ⟨0, fun _ ↦ 1, fun _ ↦ one_ne_zero, Or.inl ⟨α, fun m i ↦ ?_⟩⟩
  simp only [rescaleCoeff, div_one, one_mul, add_zero]
  let cα : ℤ → ℤ → ℂ := fun m i ↦ if i = 0 then (m : ℂ) * (α + m) else ((m + i : ℤ) : ℂ)
  have hα_lie : ∀ m n i : ℤ,
      cα n i * cα m (n + i) - cα m i * cα n (m + i) = ((n - m : ℤ) : ℂ) * cα (m + n) i := by
    intro m n i; dsimp only [cα]
    by_cases hi : i = 0
    · subst hi; simp only [add_zero, ↓reduceIte]
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hm, hn] <;> ring
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ a b : ℤ, ((a + i : ℤ) : ℂ) *
          (if a + i = 0 then (b : ℂ) * (α + b) else ((b + (a + i) : ℤ) : ℂ)) =
          ((a + i : ℤ) : ℂ) * ((b + a + i : ℤ) : ℂ) := fun a b ↦ by
        by_cases h : a + i = 0 <;> [simp [h]; (simp only [h, ↓reduceIte]; push_cast; ring)]
      rw [hterm n m, hterm m n]; push_cast; ring
  exact coeff_eq_of_small (c₂ := cα) hc.lie hα_lie (fun i ↦ hsm (-2) (by decide) i)
    (fun i ↦ hsm (-1) (by decide) i)
    (fun i ↦ by dsimp [cα]; rw [hc.c0 i, zero_add]; split_ifs with hi <;> simp [hi])
    (fun i ↦ hsm 1 (by decide) i) (fun i ↦ hsm 2 (by decide) i) m i

private lemma exists_rescale_ray_up (N : ℤ) (r : ℤ → ℂ) (hr : ∀ i ≥ N, r i ≠ 0) :
    ∃ u : ℤ → ℂ, (∀ i, u i ≠ 0) ∧ (∀ i ≤ N, u i = 1) ∧
      (∀ i ≥ N, u (i + 1) = r i * u i) := by
  let f : ℕ → ℂ := Nat.rec 1 (fun n acc ↦ r (N + (n : ℤ)) * acc)
  have hf : ∀ n : ℕ, f n ≠ 0 := fun n ↦ Nat.rec one_ne_zero
    (fun k ih ↦ mul_ne_zero (hr _ (by omega)) ih) n
  let u : ℤ → ℂ := fun i ↦ if N ≤ i then f (i - N).toNat else 1
  refine ⟨u, fun i ↦ by dsimp [u]; split_ifs <;> [exact hf _; exact one_ne_zero], fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · dsimp [u]; split_ifs with h
    · rw [show i = N by omega]; simp [f]
    · rfl
  · dsimp [u]; simp only [hi, show N ≤ i + 1 by omega, ↓reduceIte]
    rw [show (i + 1 - N).toNat = (i - N).toNat + 1 by omega]
    change r (N + ((i - N).toNat : ℤ)) * f (i - N).toNat = r i * f (i - N).toNat
    rw [show N + ((i - N).toNat : ℤ) = i by omega]

/-- Builds a nonzero diagonal rescaling normalizing downward ratios on `(-∞, M]`. -/
theorem exists_rescale_ray_down (M : ℤ) (r : ℤ → ℂ) (hr : ∀ i ≤ M, r i ≠ 0) :
    ∃ u : ℤ → ℂ, (∀ i, u i ≠ 0) ∧ (∀ i ≥ M, u i = 1) ∧
      (∀ i ≤ M, u (i - 1) = r i * u i) := by
  obtain ⟨v, hv, hv_le, hv_step⟩ := exists_rescale_ray_up (-M) (fun k ↦ r (-k))
    (fun k hk ↦ hr (-k) (by omega))
  exact ⟨fun i ↦ v (-i), fun i ↦ hv (-i), fun i hi ↦ hv_le (-i) (by omega), fun i hi ↦ by
    simpa [show -(i - 1) = -i + 1 by omega] using hv_step (-i) (by omega)⟩

end AbstractCoeffs

section Sl2AndRays

private lemma exists_sq_eq (z : ℂ) : ∃ s : ℂ, s * s = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_ge : |z.re| ≤ r :=
    Real.sqrt_sq_eq_abs z.re ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg z.im])
  let a : ℝ := Real.sqrt ((r + z.re) / 2); let b : ℝ := Real.sqrt ((r - z.re) / 2)
  have ha2 : a * a = (r + z.re) / 2 := Real.mul_self_sqrt (by linarith [(abs_le.mp hr_ge).1])
  have hb2 : b * b = (r - z.re) / 2 := Real.mul_self_sqrt (by linarith [(abs_le.mp hr_ge).2])
  have hab : 2 * (a * b) = |z.im| := by
    have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
    have hprod : (2 * (a * b)) ^ 2 = z.im ^ 2 := by
      rw [show (2 * (a * b)) ^ 2 = 4 * ((a * a) * (b * b)) by ring, ha2, hb2]; linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (a * b)), hprod, Real.sqrt_sq_eq_abs]
  by_cases him : 0 ≤ z.im
  · exact ⟨⟨a, b⟩, Complex.ext (by simp; linarith) (by simp; linarith [abs_of_nonneg him])⟩
  · exact ⟨⟨a, -b⟩, Complex.ext (by simp; linarith)
      (by simp; linarith [abs_of_neg (not_le.mp him)])⟩

/-- Quadratic formula for the `sl₂`-product `c 1 i * c (-1) (i + 1)`. -/
theorem sl2_product {lam : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c) :
    ∃ β : ℂ, ∀ i : ℤ,
      c 1 i * c (-1) (i + 1) = (lam + (i : ℂ) + β) * (lam + (i : ℂ) + 1 - β) := by
  let d : ℤ → ℂ := fun i ↦ c 1 i * c (-1) (i + 1)
  have hstep : ∀ i : ℤ, d i - d (i - 1) = 2 * (lam + (i : ℂ)) := fun i ↦ by
    have h := hc.lie (-1) 1 i
    rw [show (-1 : ℤ) + 1 = 0 by omega, hc.c0 i, show (-1 : ℤ) + i = i - 1 by omega,
      show (1 : ℤ) + i = i + 1 by omega] at h
    dsimp only [d]; rw [show i - 1 + 1 = i by omega]; push_cast at h; linear_combination h
  let C : ℂ := d 0 - lam * (lam + 1)
  have hd : ∀ i : ℤ, d i = (lam + (i : ℂ)) * (lam + (i : ℂ) + 1) + C := fun i ↦ by
    by_cases hi : 0 ≤ i
    · exact prop_up (P := fun j ↦ d j = (lam + (j : ℂ)) * (lam + (j : ℂ) + 1) + C) (a := 0)
        (by dsimp [C]; push_cast; ring) (fun j _ _ hj ↦ by
          have hs := hstep (j + 1); rw [add_sub_cancel_right] at hs
          push_cast at hs ⊢; linear_combination hs + hj) hi
    · exact prop_down (P := fun j ↦ d j = (lam + (j : ℂ)) * (lam + (j : ℂ) + 1) + C) (b := 0)
        (by dsimp [C]; push_cast; ring)
        (fun j _ _ hj ↦ by have hs := hstep j; push_cast at hs ⊢; linear_combination -hs + hj)
        (by omega)
  obtain ⟨s, hs⟩ := exists_sq_eq (1 - 4 * C)
  exact ⟨(1 + s) / 2, fun i ↦ by
    rw [show c 1 i * c (-1) (i + 1) = d i from rfl, hd i]; linear_combination hs / 4⟩

private lemma ray_delta_K {lam β : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c) (N : ℤ)
    (ha : ∀ i ≥ N, c 1 i = lam + (i : ℂ) + β)
    (hb : ∀ i ≥ N + 1, c (-1) i = lam + (i : ℂ) - β)
    (hnb : ∀ i ≥ N, lam + (i : ℂ) + 1 - β ≠ 0) :
    ∃ K : ℂ, (K = 0 ∨ K = -2 * β * (β - 1) * (2 * β - 1)) ∧
      ∀ i ≥ N, c 2 i =
        lam + (i : ℂ) + 2 * β + K / ((lam + (i : ℂ) + 1 - β) * (lam + (i : ℂ) + 2 - β)) := by
  let δ : ℤ → ℂ := fun i ↦ c 2 i - (lam + (i : ℂ) + 2 * β)
  let f : ℤ → ℂ := fun i ↦ (lam + (i : ℂ) + 1 - β) * (lam + (i : ℂ) + 2 - β) * δ i
  have hf_const : ∀ i ≥ N, f i = f N := fun i hi ↦
    prop_up (P := fun j ↦ f j = f N) rfl (fun j hj _ hfj ↦ by
      have h := hc.lie_m1_2 (j + 1)
      rw [show j + 1 + 2 = j + 3 by omega, add_sub_cancel_right, hb (j + 3) (by omega),
        hb (j + 1) (by omega), ha (j + 1) (by omega)] at h
      have hδ : (lam + ((j + 1 : ℤ) : ℂ) + 2 - β) * δ (j + 1) =
          (lam + ((j + 1 : ℤ) : ℂ) - β) * δ j := by
        dsimp [δ]; push_cast at h ⊢; linear_combination h
      rw [← hfj]; dsimp [f]; push_cast at hδ ⊢
      linear_combination (lam + (j : ℂ) + 2 - β) * hδ) hi
  let K : ℂ := f N
  have hc2 : ∀ i ≥ N, c 2 i = lam + (i : ℂ) + 2 * β +
      K / ((lam + (i : ℂ) + 1 - β) * (lam + (i : ℂ) + 2 - β)) := fun i hi ↦ by
    have h2 : lam + (i : ℂ) + 2 - β ≠ 0 := fun h0 ↦
      hnb (i + 1) (by omega) (by push_cast; linear_combination h0)
    have hδ : δ i = K / ((lam + (i : ℂ) + 1 - β) * (lam + (i : ℂ) + 2 - β)) := by
      rw [eq_div_iff (mul_ne_zero (hnb i hi) h2)]; linear_combination hf_const i hi
    dsimp [δ] at hδ; linear_combination hδ
  let x : ℂ := lam + (N : ℂ) - β
  have hxk : ∀ k : ℕ, x + ((k + 1 : ℕ) : ℂ) ≠ 0 := fun k h0 ↦
    hnb (N + k) (by omega) (by dsimp [x] at h0; push_cast at h0 ⊢; linear_combination h0)
  have hka : ∀ k : ℕ, c 1 (N + (k : ℤ)) = x + (k : ℂ) + 2 * β := fun k ↦ by
    rw [ha (N + k) (by omega)]; push_cast; dsimp [x]; ring
  have hkc2 : ∀ k : ℕ, c 2 (N + (k : ℤ)) =
      x + (k : ℂ) + 3 * β + K / ((x + (k : ℂ) + 1) * (x + (k : ℂ) + 2)) := fun k ↦ by
    rw [hc2 (N + k) (by omega)]; push_cast; dsimp [x]
    rw [show lam + ((N : ℂ) + (k : ℂ)) + 1 - β = lam + (N : ℂ) - β + (k : ℂ) + 1 by ring,
      show lam + ((N : ℂ) + (k : ℂ)) + 2 - β = lam + (N : ℂ) - β + (k : ℂ) + 2 by ring]; ring
  have hc3 : ∀ k : ℕ, c 3 (N + (k : ℤ)) = c 2 (N + (k : ℤ)) * c 1 (N + ((k + 2 : ℕ) : ℤ)) -
      c 1 (N + (k : ℤ)) * c 2 (N + ((k + 1 : ℕ) : ℤ)) := fun k ↦ by
    have h := hc.lie 1 2 (N + (k : ℤ)); norm_num at h
    rw [show (2 : ℤ) + (N + (k : ℤ)) = N + ((k + 2 : ℕ) : ℤ) by omega,
      show (1 : ℤ) + (N + (k : ℤ)) = N + ((k + 1 : ℕ) : ℤ) by omega] at h; linear_combination -h
  have hc4 : ∀ k : ℕ, 2 * c 4 (N + (k : ℤ)) = c 3 (N + (k : ℤ)) * c 1 (N + ((k + 3 : ℕ) : ℤ)) -
      c 1 (N + (k : ℤ)) * c 3 (N + ((k + 1 : ℕ) : ℤ)) := fun k ↦ by
    have h := hc.lie 1 3 (N + (k : ℤ)); norm_num at h
    rw [show (3 : ℤ) + (N + (k : ℤ)) = N + ((k + 3 : ℕ) : ℤ) by omega,
      show (1 : ℤ) + (N + (k : ℤ)) = N + ((k + 1 : ℕ) : ℤ) by omega] at h; linear_combination -h
  have hrel : 6 * (c 3 (N + (0 : ℕ)) * c 2 (N + (3 : ℕ)) -
      c 2 (N + (0 : ℕ)) * c 3 (N + (2 : ℕ))) = (2 * c 4 (N + (0 : ℕ))) * c 1 (N + (4 : ℕ)) -
        c 1 (N + (0 : ℕ)) * (2 * c 4 (N + (1 : ℕ))) := by
    have ha5 := hc.lie 1 4 N; have hb5 := hc.lie 2 3 N; norm_num at ha5 hb5
    rw [show (4 : ℤ) + N = N + (4 : ℕ) by omega, show (1 : ℤ) + N = N + (1 : ℕ) by omega] at ha5
    rw [show (3 : ℤ) + N = N + (3 : ℕ) by omega, show (2 : ℤ) + N = N + (2 : ℕ) by omega] at hb5
    rw [show N + ((0 : ℕ) : ℤ) = N by omega]; linear_combination -2 * ha5 + 6 * hb5
  rw [hc4 0, hc4 1, hc3 0, hc3 1, hc3 2, hka 0, hka 1, hka 2, hka 3, hka 4,
    hkc2 0, hkc2 1, hkc2 2, hkc2 3] at hrel; push_cast at hrel
  have hx1 : x + 1 ≠ 0 := by simpa using hxk 0
  have hx2 : x + 2 ≠ 0 := by simpa [show ((1 + 1 : ℕ) : ℂ) = 2 by norm_num] using hxk 1
  have hx3 : x + 3 ≠ 0 := by simpa [show ((2 + 1 : ℕ) : ℂ) = 3 by norm_num] using hxk 2
  have hx4 : x + 4 ≠ 0 := by simpa [show ((3 + 1 : ℕ) : ℂ) = 4 by norm_num] using hxk 3
  have hx5 : x + 5 ≠ 0 := by simpa [show ((4 + 1 : ℕ) : ℂ) = 5 by norm_num] using hxk 4
  rw [show x + 0 + 1 = x + 1 by ring, show x + 0 + 2 = x + 2 by ring,
    show x + 1 + 1 = x + 2 by ring, show x + 1 + 2 = x + 3 by ring,
    show x + 2 + 1 = x + 3 by ring, show x + 2 + 2 = x + 4 by ring,
    show x + 3 + 1 = x + 4 by ring, show x + 3 + 2 = x + 5 by ring] at hrel
  field_simp [hx1, hx2, hx3, hx4, hx5] at hrel
  have hK : 8 * K * (K + 2 * β * (β - 1) * (2 * β - 1)) = 0 := by linear_combination -hrel / 6
  exact ⟨K, (mul_eq_zero.mp hK).imp (fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num))
    (fun h ↦ by linear_combination h), hc2⟩

private lemma ray_cm2_of_K_zero {lam β : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c)
    (N : ℤ) (ha : ∀ i ≥ N, c 1 i = lam + (i : ℂ) + β)
    (hb : ∀ i ≥ N + 1, c (-1) i = lam + (i : ℂ) - β)
    (hc2 : ∀ i ≥ N, c 2 i = lam + (i : ℂ) + 2 * β)
    (hna : ∀ i ≥ N, lam + (i : ℂ) + β ≠ 0) :
    ∀ i ≥ N + 2, c (-2) i = lam + (i : ℂ) - 2 * β := by
  let ε : ℤ → ℂ := fun i ↦ c (-2) i - (lam + (i : ℂ) - 2 * β)
  let g : ℤ → ℂ := fun i ↦ (lam + (i : ℂ) - 2 + β) * (lam + (i : ℂ) - 1 + β) * ε i
  have hg_const : ∀ i ≥ N + 2, g i = g (N + 2) := fun i hi ↦
    prop_up (P := fun j ↦ g j = g (N + 2)) rfl (fun j hj _ hgj ↦ by
      have h := hc.lie_1_m2 j; rw [ha (j - 2) (by omega), ha j (by omega), hb j (by omega)] at h
      have hε : (lam + (j : ℂ) - 2 + β) * ε j = (lam + (j : ℂ) + β) * ε (j + 1) := by
        dsimp [ε]; push_cast at h ⊢; linear_combination h
      rw [← hgj]; dsimp [g]; push_cast; linear_combination -(lam + (j : ℂ) - 1 + β) * hε) hi
  let L : ℂ := g (N + 2)
  have hna' : ∀ i ≥ N + 2, ∀ k : ℤ, -2 ≤ k → lam + (i : ℂ) + (k : ℂ) + β ≠ 0 := fun i hi k hk h ↦
    hna (i + k) (by omega) (by push_cast; linear_combination h)
  have hcm2 : ∀ i ≥ N + 2, c (-2) i = lam + (i : ℂ) - 2 * β +
      L / ((lam + (i : ℂ) - 2 + β) * (lam + (i : ℂ) - 1 + β)) := fun i hi ↦ by
    have hε : ε i = L / ((lam + (i : ℂ) - 2 + β) * (lam + (i : ℂ) - 1 + β)) := by
      rw [eq_div_iff (mul_ne_zero (by simpa [sub_eq_add_neg] using hna' i hi (-2) (by omega))
        (by simpa [sub_eq_add_neg] using hna' i hi (-1) (by omega)))]
      linear_combination hg_const i hi
    dsimp [ε] at hε; linear_combination hε
  have hpoly : ∀ i ≥ N + 2,
      L * ((lam + (i : ℂ)) ^ 2 + (4 * β - 2) * (lam + (i : ℂ)) + 3 * β ^ 2 - 3 * β) = 0 := by
    intro i hi; have h := hc.lie_m2_2 i
    rw [hc2 i (by omega), hc2 (i - 2) (by omega), hcm2 i hi, hcm2 (i + 2) (by omega)] at h
    push_cast at h
    have hd1 : lam + (i : ℂ) - 2 + β ≠ 0 := by
      simpa [sub_eq_add_neg] using hna' i hi (-2) (by omega)
    have hd2 : lam + (i : ℂ) - 1 + β ≠ 0 := by
      simpa [sub_eq_add_neg] using hna' i hi (-1) (by omega)
    have hd4 : lam + (i : ℂ) + 1 + β ≠ 0 := by simpa using hna' i hi 1 (by omega)
    rw [show lam + ((i : ℂ) + 2) - 2 + β = lam + (i : ℂ) + β by ring,
      show lam + ((i : ℂ) + 2) - 1 + β = lam + (i : ℂ) + 1 + β by ring] at h
    field_simp [hd1, hd2, hna i (by omega), hd4] at h; linear_combination -h / 2
  have hp0 := hpoly (N + 2) (by omega); have hp1 := hpoly (N + 3) (by omega)
  have hp2 := hpoly (N + 4) (by omega); push_cast at hp0 hp1 hp2
  exact fun i hi ↦ by
    rw [hcm2 i hi, show L = 0 by linear_combination (hp2 - 2 * hp1 + hp0) / 2, zero_div, add_zero]

private lemma positive_ray_normal_form {lam β : ℂ} {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs lam c) (N : ℤ)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (lam + (i : ℂ) + β) * (lam + (i : ℂ) + 1 - β))
    (hna : ∀ i ≥ N, lam + (i : ℂ) + β ≠ 0) (hnb : ∀ i ≥ N, lam + (i : ℂ) + 1 - β ≠ 0) :
    ∃ (u : ℤ → ℂ) (β' : ℂ), (∀ i, u i ≠ 0) ∧ (∀ i ≤ N, u i = 1) ∧ (β' = β ∨ β' = 1 - β) ∧
      (∀ i ≥ N, rescaleCoeff u c 1 i = lam + (i : ℂ) + β') ∧
      (∀ i ≥ N + 1, rescaleCoeff u c (-1) i = lam + (i : ℂ) - β') ∧
      (∀ i ≥ N, rescaleCoeff u c 2 i = lam + (i : ℂ) + 2 * β') ∧
      (∀ i ≥ N + 2, rescaleCoeff u c (-2) i = lam + (i : ℂ) - 2 * β') := by
  have ha_ne : ∀ i ≥ N, c 1 i ≠ 0 := fun i hi h0 ↦ by
    have := hd i; rw [h0, zero_mul] at this; exact mul_ne_zero (hna i hi) (hnb i hi) this.symm
  obtain ⟨u₁, hu₁, hu₁_le, hu₁_step⟩ := exists_rescale_ray_up N
    (fun i ↦ c 1 i / (lam + (i : ℂ) + β)) (fun i hi ↦ div_ne_zero (ha_ne i hi) (hna i hi))
  set c₁ := rescaleCoeff u₁ c; have hc₁ : IsIndecWittCoeffs lam c₁ := hc.rescale hu₁
  have ha₁ : ∀ i ≥ N, c₁ 1 i = lam + (i : ℂ) + β := fun i hi ↦ by
    simp only [c₁, rescaleCoeff, show (1 : ℤ) + i = i + 1 by omega, hu₁_step i hi]
    field_simp [hu₁ i, ha_ne i hi, hna i hi]
  have hb₁ : ∀ i ≥ N + 1, c₁ (-1) i = lam + (i : ℂ) - β := fun i hi ↦ by
    have hprod := rescaleCoeff_prod hu₁ c (i - 1); rw [hd (i - 1), sub_add_cancel] at hprod
    change c₁ 1 (i - 1) * c₁ (-1) i = _ at hprod; rw [ha₁ (i - 1) (by omega)] at hprod
    exact eq_of_mul_sub_eq_zero (hna (i - 1) (by omega))
      (by push_cast at hprod ⊢; linear_combination hprod)
  obtain ⟨K, hK, hc2₁⟩ := ray_delta_K hc₁ N ha₁ hb₁ hnb
  rcases hK with rfl | rfl
  · have hc2₁' : ∀ i ≥ N, c₁ 2 i = lam + (i : ℂ) + 2 * β := fun i hi ↦ by
      rw [hc2₁ i hi, zero_div, add_zero]
    exact ⟨u₁, β, hu₁, hu₁_le, Or.inl rfl, ha₁, hb₁, hc2₁',
      ray_cm2_of_K_zero hc₁ N ha₁ hb₁ hc2₁' hna⟩
  · obtain ⟨w, hw, hw_le, hw_step⟩ := exists_rescale_ray_up N
      (fun i ↦ (lam + (i : ℂ) + β) / (lam + (i : ℂ) + 1 - β))
      (fun i hi ↦ div_ne_zero (hna i hi) (hnb i hi))
    let u : ℤ → ℂ := fun i ↦ w i * u₁ i
    have hu : ∀ i, u i ≠ 0 := fun i ↦ mul_ne_zero (hw i) (hu₁ i)
    have hrew : ∀ m i : ℤ, rescaleCoeff u c m i = rescaleCoeff w c₁ m i := fun m i ↦ by
      simp only [u, c₁, rescaleCoeff]; field_simp [hw (m + i), hu₁ (m + i)]
    set c₂ := rescaleCoeff u c; have hc₂ : IsIndecWittCoeffs lam c₂ := hc.rescale hu
    have ha₂ : ∀ i ≥ N, c₂ 1 i = lam + (i : ℂ) + (1 - β) := fun i hi ↦ by
      rw [show c₂ 1 i = rescaleCoeff w c₁ 1 i from hrew 1 i]
      simp only [rescaleCoeff, show (1 : ℤ) + i = i + 1 by omega, hw_step i hi, ha₁ i hi]
      field_simp [hw i, hna i hi, hnb i hi]; ring
    have hb₂ : ∀ i ≥ N + 1, c₂ (-1) i = lam + (i : ℂ) - (1 - β) := fun i hi ↦ by
      rw [show c₂ (-1) i = rescaleCoeff w c₁ (-1) i from hrew (-1) i]
      simp only [rescaleCoeff, show (-1 : ℤ) + i = i - 1 by omega, hb₁ i hi]
      have hws := hw_step (i - 1) (by omega); rw [sub_add_cancel] at hws; rw [hws]
      have hnb' : lam + ((i - 1 : ℤ) : ℂ) + 1 - β ≠ 0 := hnb (i - 1) (by omega)
      field_simp [hw (i - 1), hnb']; push_cast; ring
    have hc2₂ : ∀ i ≥ N, c₂ 2 i = lam + (i : ℂ) + 2 * (1 - β) := fun i hi ↦ by
      rw [show c₂ 2 i = rescaleCoeff w c₁ 2 i from hrew 2 i]
      simp only [rescaleCoeff, show (2 : ℤ) + i = i + 2 by omega, hc2₁ i hi]
      have hw1 := hw_step i hi; have hw2 := hw_step (i + 1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at hw2; rw [hw2, hw1]
      have hd2 : lam + (i : ℂ) + 2 - β ≠ 0 := fun h0 ↦
        hnb (i + 1) (by omega) (by push_cast; linear_combination h0)
      have ha2 : lam + (i : ℂ) + 1 + β ≠ 0 := fun h0 ↦
        hna (i + 1) (by omega) (by push_cast; linear_combination h0)
      push_cast; rw [show lam + ((i : ℂ) + 1) + β = lam + (i : ℂ) + 1 + β by ring,
        show lam + ((i : ℂ) + 1) + 1 - β = lam + (i : ℂ) + 2 - β by ring]
      field_simp [hw i, hnb i hi, hd2, hna i hi, ha2]; ring
    exact ⟨u, 1 - β, hu, fun i hi ↦ by simp [u, hw_le i hi, hu₁_le i hi], Or.inr rfl, ha₂, hb₂,
      hc2₂, ray_cm2_of_K_zero hc₂ N ha₂ hb₂ hc2₂
        (fun i hi ↦ by simpa [add_sub_assoc] using hnb i hi)⟩

/-- Simultaneously normalizes structure constants on upper and lower rays. -/
theorem two_ray_normal_form {lam β : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c)
    (N M : ℤ) (hMN : M ≤ N)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (lam + (i : ℂ) + β) * (lam + (i : ℂ) + 1 - β))
    (hnaP : ∀ i ≥ N, lam + (i : ℂ) + β ≠ 0) (hnbP : ∀ i ≥ N, lam + (i : ℂ) + 1 - β ≠ 0)
    (hnaN : ∀ i ≤ M, lam + (i : ℂ) - β ≠ 0) (hnbN : ∀ i ≤ M, lam + (i : ℂ) - 1 + β ≠ 0) :
    ∃ (u : ℤ → ℂ) (β₁ β₂ : ℂ), (∀ i, u i ≠ 0) ∧ (β₁ = β ∨ β₁ = 1 - β) ∧ (β₂ = β ∨ β₂ = 1 - β) ∧
      (∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        N ≤ i → N ≤ m + i → rescaleCoeff u c m i = lam + (i : ℂ) + (m : ℂ) * β₁) ∧
      (∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        i ≤ M → m + i ≤ M → rescaleCoeff u c m i = lam + (i : ℂ) + (m : ℂ) * β₂) := by
  obtain ⟨u₁, β₁, hu₁, _, hβ₁, ha₁, hb₁, hc2₁, hcm2₁⟩ :=
    positive_ray_normal_form hc N hd hnaP hnbP
  set c₁ := rescaleCoeff u₁ c; let cf : ℤ → ℤ → ℂ := fun m i ↦ -c₁ (-m) (-i)
  have hdf : ∀ i : ℤ, cf 1 i * cf (-1) (i + 1) =
      (-lam + (i : ℂ) + β) * (-lam + (i : ℂ) + 1 - β) := fun i ↦ by
    dsimp [cf]; have h := rescaleCoeff_prod hu₁ c (-i - 1); rw [hd (-i - 1)] at h
    rw [show -i - 1 + 1 = -i by omega] at h; rw [show -(i + 1) = -i - 1 by omega, neg_mul_neg,
      mul_comm, h]; push_cast; ring
  obtain ⟨v, β₂, hv, hv_le, hβ₂, hfa, hfb, hfc2, hfcm2⟩ :=
    positive_ray_normal_form (hc.rescale hu₁).flip (-M) hdf
      (fun i hi h0 ↦ hnaN (-i) (by omega) (by push_cast; linear_combination -h0))
      (fun i hi h0 ↦ hnbN (-i) (by omega) (by push_cast; linear_combination -h0))
  let u : ℤ → ℂ := fun i ↦ v (-i) * u₁ i
  have hcomp : ∀ m i : ℤ, rescaleCoeff u c m i = rescaleCoeff (fun j ↦ v (-j)) c₁ m i :=
    fun m i ↦ by simp only [u, c₁, rescaleCoeff]; field_simp [hv (-(m + i)), hu₁ (m + i)]
  have hge : ∀ m i : ℤ, M ≤ i → M ≤ m + i → rescaleCoeff u c m i = c₁ m i := fun m i h1 h2 ↦ by
    rw [hcomp m i, rescaleCoeff_eq_of_eq (fun j ↦ hv (-j)) c₁
      (by rw [hv_le (-i) (by omega), hv_le (-(m + i)) (by omega)])]
  have hbr : ∀ m i : ℤ, rescaleCoeff u c m i = -rescaleCoeff v cf (-m) (-i) := fun m i ↦ by
    rw [hcomp]; simp only [cf, rescaleCoeff, neg_neg, show -m + -i = -(m + i) by omega]; ring
  exact ⟨u, β₁, β₂, fun i ↦ mul_ne_zero (hv (-i)) (hu₁ i), hβ₁, hβ₂,
    fun m hm i h1 h2 ↦ by
      rw [hge m i (by omega) (by omega)]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        [rw [hcm2₁ i (by omega)]; rw [hb₁ i (by omega)];
         rw [ha₁ i (by omega)]; rw [hc2₁ i (by omega)]] <;> (push_cast; ring),
    fun m hm i h1 h2 ↦ by
      rw [hbr]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        [rw [show -(-2 : ℤ) = 2 by omega, hfc2 (-i) (by omega)];
         rw [show -(-1 : ℤ) = 1 by omega, hfa (-i) (by omega)];
         rw [hfb (-i) (by omega)]; rw [hfcm2 (-i) (by omega)]] <;> (push_cast; ring)⟩

end Sl2AndRays

section ClassificationCases

/-- Classifies indecomposable Witt weight coefficients with no integer roots. -/
theorem classify_no_int_roots {lam β : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (lam + (i : ℂ) + β) * (lam + (i : ℂ) + 1 - β))
    (hna : ∀ i : ℤ, lam + (i : ℂ) + β ≠ 0) (hnb : ∀ i : ℤ, lam + (i : ℂ) + 1 - β ≠ 0) :
    MatchesStandard c := by
  obtain ⟨u₁, β', hu₁, _, hβ', ha₁, hb₁, hc2₁, hcm2₁⟩ :=
    positive_ray_normal_form hc 0 hd (fun i _ ↦ hna i) (fun i _ ↦ hnb i)
  apply MatchesStandard.of_rescale hu₁; set c₁ := rescaleCoeff u₁ c
  have hc₁ : IsIndecWittCoeffs lam c₁ := hc.rescale hu₁
  have hd₁ : ∀ i : ℤ, c₁ 1 i * c₁ (-1) (i + 1) =
      (lam + (i : ℂ) + β') * (lam + (i : ℂ) + 1 - β') := fun i ↦ by
    rw [rescaleCoeff_prod hu₁ c i, hd i]; rcases hβ' with rfl | rfl <;> ring
  have hna' : ∀ i : ℤ, lam + (i : ℂ) + β' ≠ 0 := fun i ↦ by
    rcases hβ' with rfl | rfl; · exact hna i
    · simpa [add_sub_assoc] using hnb i
  have hnb' : ∀ i : ℤ, lam + (i : ℂ) - β' ≠ 0 := fun i h0 ↦ by
    rcases hβ' with rfl | rfl
    · exact hnb (i - 1) (by push_cast; linear_combination h0)
    · exact hna (i - 1) (by push_cast; linear_combination h0)
  have hb_ne : ∀ i : ℤ, c₁ (-1) i ≠ 0 := fun i h0 ↦ by
    have h := hd₁ (i - 1); rw [sub_add_cancel, h0, mul_zero] at h
    exact mul_ne_zero (hna' (i - 1))
      (fun hz ↦ hnb' i (by push_cast at hz; linear_combination hz)) h.symm
  obtain ⟨u₂, hu₂, hu₂_ge, hu₂_step⟩ := exists_rescale_ray_down 0
    (fun i ↦ c₁ (-1) i / (lam + (i : ℂ) - β')) (fun i _ ↦ div_ne_zero (hb_ne i) (hnb' i))
  apply MatchesStandard.of_rescale hu₂; set c₂ := rescaleCoeff u₂ c₁
  have hc₂ : IsIndecWittCoeffs lam c₂ := hc₁.rescale hu₂
  have hge : ∀ m i : ℤ, 0 ≤ i → 0 ≤ m + i → c₂ m i = c₁ m i := fun m i h1 h2 ↦
    rescaleCoeff_eq_of_eq hu₂ c₁ (by rw [hu₂_ge i h1, hu₂_ge (m + i) h2])
  have hb₂ : ∀ i : ℤ, c₂ (-1) i = lam + (i : ℂ) - β' := fun i ↦ by
    by_cases hi : i ≤ 0
    · simp only [c₂, rescaleCoeff, show (-1 : ℤ) + i = i - 1 by omega, hu₂_step i hi]
      field_simp [hu₂ i, hb_ne i, hnb' i]
    · rw [hge (-1) i (by omega) (by omega), hb₁ i (by omega)]
  have ha₂ : ∀ i : ℤ, c₂ 1 i = lam + (i : ℂ) + β' := fun i ↦ by
    have hprod := rescaleCoeff_prod hu₂ c₁ i
    rw [hd₁ i] at hprod; change c₂ 1 i * c₂ (-1) (i + 1) = _ at hprod; rw [hb₂ (i + 1)] at hprod
    exact eq_of_mul_sub_eq_zero (hnb' (i + 1)) (by push_cast at hprod ⊢; linear_combination hprod)
  have hc2_all : ∀ i : ℤ, c₂ 2 i = lam + (i : ℂ) + 2 * β' := fun i ↦ by
    by_cases hi : 0 ≤ i; · rw [hge 2 i hi (by omega), hc2₁ i hi]
    · exact prop_down (P := fun j ↦ c₂ 2 j = lam + (j : ℂ) + 2 * β') (b := 0)
        (by rw [hge 2 0 (le_refl 0) (by omega), hc2₁ 0 (le_refl 0)]) (fun j _ _ hj ↦ by
          have h := hc₂.lie_m1_2 j; rw [hb₂ (j + 2), hb₂ j, ha₂ j, hj] at h
          exact eq_of_mul_sub_eq_zero (hnb' j) (by push_cast at h ⊢; linear_combination -h))
        (by omega)
  have hcm2_all : ∀ i : ℤ, c₂ (-2) i = lam + (i : ℂ) - 2 * β' := fun i ↦ by
    by_cases hi : 2 ≤ i; · rw [hge (-2) i (by omega) (by omega), hcm2₁ i hi]
    · exact prop_down (P := fun j ↦ c₂ (-2) j = lam + (j : ℂ) - 2 * β') (b := 2)
        (by rw [hge (-2) 2 (by omega) (by omega), hcm2₁ 2 (le_refl 2)]) (fun j _ _ hj ↦ by
          have h := hc₂.lie_1_m2 (j - 1)
          rw [show j - 1 - 2 = j - 3 by omega, sub_add_cancel, ha₂ (j - 3), ha₂ (j - 1),
            hb₂ (j - 1), hj] at h
          exact eq_of_mul_sub_eq_zero (hna' (j - 3)) (by push_cast at h ⊢; linear_combination h))
        (by omega)
  exact matchesStandard_of_vAlphaBeta_small hc₂ β' (fun i ↦ by rw [hcm2_all i]; ring)
    (fun i ↦ by rw [hb₂ i]; ring) (fun i ↦ by rw [ha₂ i]; ring) hc2_all


end ClassificationCases

end Papers.arxiv_2607_08389
