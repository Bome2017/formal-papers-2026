module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2607_02832.Defs

/-!
# Affine Coordinate Encodings, Rational-Slope Level Sets, and Range Multiplicity Bounds

This module formalizes Section 3 of Samuel Korsky, *North-East Lattice
Paths with Few Collinear Vertices* (`arXiv:2607.02832v1`), including the invertible affine
coordinate transformations `(t, S_t) ↦ (t - S_t, S_t)` and `(t, D_t) ↦ ((t - D_t)/2, (t + D_t)/2)`,
the rational-slope level-set multiplicity bounds for `D_t^{p, q} = q S_t - p t`, and the range
lower bound from bounded level multiplicity.

## Main declarations

- `Papers.arxiv_2607_02832.affineCoordEquiv` and `Papers.arxiv_2607_02832.diagCoordEquiv`:
  invertible affine equivalences preserving `Collinear ℝ`.
- `Papers.arxiv_2607_02832.collinear_image_affineEquiv_iff`: collinearity invariance under affine
  equivalences on `ℝ × ℝ`.
- `Papers.arxiv_2607_02832.NorthEastPath.slopeSeq` and
  `Papers.arxiv_2607_02832.NorthEastPath.card_filter_slopeSeq_le`: rational-slope sequence
  `D_t^{p, q}` and its `≤ k - 1` level-set multiplicity bound.
- `Papers.arxiv_2607_02832.le_seqRange_of_card_fiber_le`: range lower bound `(L + 1) / h - 1`
  from bounded integer level multiplicity.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`):
  - Section 3: `affineCoordEquiv`, `diagCoordEquiv`, `slopeSeq`,
    `card_filter_slopeSeq_le`.
  - : `Papers.arxiv_2607_02832.le_seqRange_of_card_fiber_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

/-! ### Affine coordinate equivalences and linear level sets -/

/-- Invertible linear equivalence `(t, s) ↦ (t - s, s)` on `ℝ × ℝ`. -/
def affineCoordLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.2)
  map_add' p q := by
    ext
    · simp; ring
    · simp
  map_smul' r p := by
    ext
    · simp; ring
    · simp
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Invertible affine coordinate equivalence `(t, S) ↦ (t - S, S)` relating `(t, S_t)` coordinates
to standard `(x, y)` coordinates. -/
def affineCoordEquiv : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  affineCoordLinearEquiv.toAffineEquiv

@[simp]
lemma affineCoordEquiv_apply (p : ℝ × ℝ) :
    affineCoordEquiv p = (p.1 - p.2, p.2) := by rfl

@[simp]
lemma affineCoordEquiv_symm_apply (q : ℝ × ℝ) :
    affineCoordEquiv.symm q = (q.1 + q.2, q.2) := by rfl

/-- Invertible linear equivalence `(t, d) ↦ ((t - d) / 2, (t + d) / 2)` on `ℝ × ℝ`. -/
noncomputable def diagCoordLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 - p.2) / 2, (p.1 + p.2) / 2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  invFun q := (q.1 + q.2, q.2 - q.1)
  left_inv p := by ext <;> simp <;> ring
  right_inv q := by ext <;> simp <;> ring

/-- Invertible affine coordinate equivalence `(t, D) ↦ ((t - D) / 2, (t + D) / 2)` relating
diagonal walk coordinates `(t, D_t)` to standard `(x, y)` coordinates. -/
noncomputable def diagCoordEquiv : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  diagCoordLinearEquiv.toAffineEquiv

@[simp]
lemma diagCoordEquiv_apply (p : ℝ × ℝ) :
    diagCoordEquiv p = ((p.1 - p.2) / 2, (p.1 + p.2) / 2) := by rfl

@[simp]
lemma diagCoordEquiv_symm_apply (q : ℝ × ℝ) :
    diagCoordEquiv.symm q = (q.1 + q.2, q.2 - q.1) := by rfl

/-- Collinearity in `ℝ × ℝ` is preserved by any affine equivalence. -/
theorem collinear_image_affineEquiv_iff (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    Collinear ℝ (e '' S) ↔ Collinear ℝ S := by
  have haux : ∀ (f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (T : Set (ℝ × ℝ)),
      Collinear ℝ T → Collinear ℝ (f '' T) := by
    intro f T hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
    rcases hcol with ⟨p₀, v, hv⟩
    refine ⟨f p₀, f.linear v, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases hv p hp with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    change f.toAffineMap (r • v +ᵥ p₀) = r • f.linear v +ᵥ f p₀
    rw [AffineMap.map_vadd]
    simp
  refine ⟨fun h ↦ ?_, haux e S⟩
  have h' := haux e.symm (e '' S) h
  have hid : (⇑e.symm '' (⇑e '' S)) = S := by
    ext x
    simp
  rwa [hid] at h'

/-- Any subset of `ℝ × ℝ` lying on a nontrivial linear level set `a * x + b * y = c` is
collinear. -/
theorem collinear_of_forall_linear_eq {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, a * p.1 + b * p.2 = c) : Collinear ℝ S := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ (ℝ × ℝ)
  rw [collinear_iff_of_mem hp₀]
  refine ⟨(b, -a), fun p hp ↦ ?_⟩
  have hrel : a * (p.1 - p₀.1) + b * (p.2 - p₀.2) = 0 := by
    have h1 := hS p hp
    have h0 := hS p₀ hp₀
    linarith
  rcases hab with ha | hb
  · refine ⟨-(p.2 - p₀.2) / a, ?_⟩
    ext
    · dsimp
      have hx : a * (p.1 - p₀.1) = -b * (p.2 - p₀.2) := by linarith
      field_simp [ha]
      linarith
    · dsimp
      field_simp [ha]
      ring
  · refine ⟨(p.1 - p₀.1) / b, ?_⟩
    ext
    · dsimp
      field_simp [hb]
      ring
    · dsimp
      have hy : b * (p.2 - p₀.2) = -a * (p.1 - p₀.1) := by linarith
      field_simp [hb]
      linarith

namespace NorthEastPath

variable {n : ℕ}

lemma realVertex_eq_affineCoordEquiv (P : NorthEastPath n) (t : Fin (n + 1)) :
    P.realVertex t = affineCoordEquiv ((t.1 : ℝ), (P.northCount t : ℝ)) := by
  ext
  · rw [realVertex_fst, P.fst_eq_sub_northCount t, affineCoordEquiv_apply]
    push_cast
    rfl
  · rw [realVertex_snd, ← northCount_def, affineCoordEquiv_apply]

lemma ofDiagWalk_realVertex_eq_diagCoordEquiv (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    (ofDiagWalk D hD0 hstep).realVertex t = diagCoordEquiv ((t.1 : ℝ), (D t : ℝ)) := by
  let P := ofDiagWalk D hD0 hstep
  have hsum : (P.vertex t).1 + (P.vertex t).2 = (t.1 : ℤ) := P.fst_add_snd_eq t
  have hdiff : (P.vertex t).2 - (P.vertex t).1 = D t := ofDiagWalk_snd_sub_fst D hD0 hstep t
  have hsumR : ((P.vertex t).1 : ℝ) + ((P.vertex t).2 : ℝ) = (t.1 : ℝ) := by exact_mod_cast hsum
  have hdiffR : ((P.vertex t).2 : ℝ) - ((P.vertex t).1 : ℝ) = (D t : ℝ) := by exact_mod_cast hdiff
  ext
  · rw [realVertex_fst, diagCoordEquiv_apply]
    dsimp
    linarith
  · rw [realVertex_snd, diagCoordEquiv_apply]
    dsimp
    linarith

/-- The rational-slope sequence `D_t^{p, q} = q * S_t - p * t` from Section 3. -/
def slopeSeq (P : NorthEastPath n) (p q : ℤ) (t : Fin (n + 1)) : ℤ :=
  q * P.northCount t - p * (t.1 : ℤ)

@[simp]
lemma slopeSeq_apply (P : NorthEastPath n) (p q : ℤ) (t : Fin (n + 1)) :
    P.slopeSeq p q t = q * P.northCount t - p * (t.1 : ℤ) := by rfl

/-- If `P` avoids `k` collinear points (`1 ≤ k`) and `(p, q) ≠ (0, 0)`, every level set of
`D_t^{p, q}` contains at most `k - 1` times. -/
theorem card_filter_slopeSeq_le (P : NorthEastPath n) {k : ℕ} (hk : 1 ≤ k)
    (hP : P.AvoidsCollinear k) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (c : ℤ) :
    (Finset.univ.filter fun t : Fin (n + 1) ↦ P.slopeSeq p q t = c).card ≤ k - 1 := by
  have hlt : (Finset.univ.filter fun t : Fin (n + 1) ↦ P.slopeSeq p q t = c).card < k := by
    refine (P.avoidsCollinear_iff_card_lt k).mp hP _ ?_
    have hlin : (-(p : ℝ)) ≠ 0 ∨ ((q : ℝ) - (p : ℝ)) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hp0 : p = 0 := by exact_mod_cast neg_eq_zero.mp hboth.1
      have hq0 : q = 0 := by
        have hqp : (q : ℝ) = (p : ℝ) := sub_eq_zero.mp hboth.2
        have hqpZ : q = p := Int.cast_injective hqp
        omega
      rcases hpq with hp | hq <;> contradiction
    refine collinear_of_forall_linear_eq (c := (c : ℝ)) hlin ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, slopeSeq_apply] at ht
    have htR : (q : ℝ) * (P.northCount t : ℝ) - (p : ℝ) * (t.1 : ℝ) = (c : ℝ) := by
      exact_mod_cast ht
    rw [realVertex_fst, realVertex_snd, P.fst_eq_sub_northCount t, ← northCount_def]
    push_cast
    linarith
  omega

/-- Every horizontal line `y = c` contains at most `k - 1` visited vertices of a `k`-collinear
avoiding path (`1 ≤ k`). -/
theorem card_filter_snd_le (P : NorthEastPath n) {k : ℕ} (hk : 1 ≤ k)
    (hP : P.AvoidsCollinear k) (c : ℤ) :
    (Finset.univ.filter fun t : Fin (n + 1) ↦ (P.vertex t).2 = c).card ≤ k - 1 := by
  have h := P.card_filter_slopeSeq_le hk hP (p := 0) (q := 1) (Or.inr one_ne_zero) c
  simpa [slopeSeq_apply, ← northCount_def] using h

/-- Every vertical line `x = c` contains at most `k - 1` visited vertices of a `k`-collinear
avoiding path (`1 ≤ k`). -/
theorem card_filter_fst_le (P : NorthEastPath n) {k : ℕ} (hk : 1 ≤ k)
    (hP : P.AvoidsCollinear k) (c : ℤ) :
    (Finset.univ.filter fun t : Fin (n + 1) ↦ (P.vertex t).1 = c).card ≤ k - 1 := by
  have h := P.card_filter_slopeSeq_le hk hP (p := 1) (q := 1) (Or.inl one_ne_zero) (-c)
  have hfilt :
      (Finset.univ.filter fun t : Fin (n + 1) ↦ (P.vertex t).1 = c) =
        Finset.univ.filter fun t : Fin (n + 1) ↦ P.slopeSeq 1 1 t = -c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, slopeSeq_apply,
      P.fst_eq_sub_northCount t]
    omega
  rwa [hfilt]

end NorthEastPath

/-! ### Range lower bound from bounded level multiplicity (Section 3, Lemma 3.1) -/

/-- Integer range `max_{0 ≤ t ≤ L} x_t - min_{0 ≤ t ≤ L} x_t` of a finite integer sequence. -/
def seqRange {L : ℕ} (x : Fin (L + 1) → ℤ) : ℤ :=
  (Finset.univ.image x).max' (by simp) - (Finset.univ.image x).min' (by simp)

lemma seqRange_def {L : ℕ} (x : Fin (L + 1) → ℤ) :
    seqRange x = (Finset.univ.image x).max' (by simp) - (Finset.univ.image x).min' (by simp) := by
  rfl

lemma seqRange_nonneg {L : ℕ} (x : Fin (L + 1) → ℤ) : 0 ≤ seqRange x :=
  sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem _ _))

lemma exists_sub_eq_seqRange {L : ℕ} (x : Fin (L + 1) → ℤ) :
    ∃ t_max t_min : Fin (L + 1), x t_max - x t_min = seqRange x := by
  have hmax_mem : (Finset.univ.image x).max' (by simp) ∈ Finset.univ.image x :=
    Finset.max'_mem _ _
  have hmin_mem : (Finset.univ.image x).min' (by simp) ∈ Finset.univ.image x :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmax_mem with ⟨t_max, -, ht_max⟩
  rcases Finset.mem_image.mp hmin_mem with ⟨t_min, -, ht_min⟩
  exact ⟨t_max, t_min, by rw [ht_max, ht_min, seqRange_def]⟩

/-- Range from bounded level multiplicity: if no integer value occurs more
than `h` times (`h ≥ 1`) among `x_0, x_1, ..., x_L`, then the range `max x - min x` is at least
`(L + 1) / h - 1`. -/
theorem le_seqRange_of_card_fiber_le {L h : ℕ} (hh : 1 ≤ h) (x : Fin (L + 1) → ℤ)
    (hmult : ∀ c : ℤ, (Finset.univ.filter fun t : Fin (L + 1) ↦ x t = c).card ≤ h) :
    ((L : ℝ) + 1) / (h : ℝ) - 1 ≤ (seqRange x : ℝ) := by
  classical
  let S : Finset ℤ := Finset.univ.image x
  have hne : S.Nonempty := by simp [S]
  let mZ : ℤ := S.min' hne
  let MZ : ℤ := S.max' hne
  have hseq : seqRange x = MZ - mZ := rfl
  have hcard_mul : L + 1 ≤ S.card * h := by
    calc
      L + 1 = (Finset.univ : Finset (Fin (L + 1))).card := (Fintype.card_fin (L + 1)).symm
      _ = ∑ c ∈ S, (Finset.univ.filter fun t : Fin (L + 1) ↦ x t = c).card :=
        Finset.card_eq_sum_card_image x Finset.univ
      _ ≤ ∑ _c ∈ S, h := Finset.sum_le_sum fun c _ ↦ hmult c
      _ = S.card * h := by simp
  have hcard_le : S.card ≤ (seqRange x).toNat + 1 := by
    calc
      S.card ≤ (Finset.range ((seqRange x).toNat + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun c ↦ (c - mZ).toNat) ?_ ?_
        · intro c hc
          simp only [Finset.mem_coe, Finset.mem_range] at hc ⊢
          have hlo : mZ ≤ c := S.min'_le c hc
          have hhi : c ≤ MZ := S.le_max' c hc
          rw [hseq]
          omega
        · intro c₁ hc₁ c₂ hc₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe] at hc₁ hc₂
          have hlo₁ : mZ ≤ c₁ := S.min'_le c₁ hc₁
          have hlo₂ : mZ ≤ c₂ := S.min'_le c₂ hc₂
          omega
      _ = (seqRange x).toNat + 1 := Finset.card_range _
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hdiv : ((L : ℝ) + 1) / (h : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ hh_pos]
    exact_mod_cast hcard_mul
  have hrange : (S.card : ℝ) - 1 ≤ (seqRange x : ℝ) := by
    have htoNat : ((seqRange x).toNat : ℤ) = seqRange x := Int.toNat_of_nonneg (seqRange_nonneg x)
    have hZ : (S.card : ℤ) - 1 ≤ seqRange x := by omega
    exact_mod_cast hZ
  linarith

end Papers.arxiv_2607_02832
