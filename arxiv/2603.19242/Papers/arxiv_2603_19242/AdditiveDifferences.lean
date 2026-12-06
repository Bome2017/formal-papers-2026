module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Tomasz Małolepszy, Janusz
   Matkowski, "Perturbations of Cauchy differences", arXiv:2603.19242 (v1),
   https://arxiv.org/abs/2603.19242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19242.Defs

/-!
# Additive Cauchy Differences with Biadditive and Functional Perturbations

Formalization of `Propositions 1–3`, `Corollaries 1–5`, and the remark after `Proposition 3` from
Section 2.1 (`Cauchy_differences.tex:284-631`) of Eszter Gselmann, Tomasz Małolepszy, and Janusz
Matkowski, *Perturbations of Cauchy differences* (`arXiv:2603.19242v1`), characterizing solutions
to additive Cauchy difference equations on semigroups, subsemigroups, subgroups, and fields.

## Main declarations

- `Papers.arxiv_2603_19242.exists_additive_of_cauchyDiff_eq_biadditive` (`Proposition 1`):
  solutions of `f (x + y) - f x - f y = B x y` on a semigroup into a field (`2 ≠ 0`) have the
  form `f x = (1 / 2) * B x x + a x` with `a` additive.
- `Papers.arxiv_2603_19242.exists_additive_of_subsemigroup_cauchyDiff_eq_mul` (`Corollary 1`):
  specialization to `B(x, y) = α * x * y` on an additive subsemigroup of a field.
- `Papers.arxiv_2603_19242.eq_zero_and_isMulAdditive_of_subsemigroup_cauchyDiff_eq_mul`
  (`Corollary 2`): `f (x * y) - f x - f y = α * x * y` on a nontrivial multiplicative
  subsemigroup forces `α = 0` and multiplicative additivity of `f`.
- `Papers.arxiv_2603_19242.exists_additive_and_unique_extension_of_Ioi_add_cauchyDiff_eq_mul` and
  `Papers.arxiv_2603_19242.eq_zero_and_unique_mul_extension_of_Ioi_mul_cauchyDiff_eq_mul`
  (Remark after `Corollary 2`): specialization to `(0, +∞)` under addition and multiplication
  and unique extension to `ℝ` (for addition) or `ℝ \ {0}` with `ft 0 = 0` (for multiplication).
- `Papers.arxiv_2603_19242.exists_additive_of_real_cauchyDiff_eq_mul` (`Corollary 3`),
  `Papers.arxiv_2603_19242.eq_zero_and_log_of_mulDomain_cauchyDiff_eq_mul` (`Corollary 4`),
  `Papers.arxiv_2603_19242.eq_zero_of_real_mul_cauchyDiff_eq_mul` (`Corollary 5`): real-line
  and multiplicative-domain specializations.
- `Papers.arxiv_2603_19242.exists_isMulAdditive_of_subgroup_cauchyDiff_eq_apply_mul`
  (`Proposition 2`): solutions of `f (x * y) - f x - f y = α (x * y)` on a subgroup of `𝔽ˣ`.
- `Papers.arxiv_2603_19242.exists_additive_of_field_cauchyDiff_eq_apply_mul` (`Proposition 3`):
  solutions of `f (x + y) - f x - f y = α (x * y)` on a field (`2 ≠ 0`, repaired `- γ` sign;
  see `README.md` Formalization Notes Item 1), paired with
  `Papers.arxiv_2603_19242.counterexample_prop3_unamended`.
- `Papers.arxiv_2603_19242.eq_zero_or_const_of_field_cauchyDiff_eq_mul_self` (Remark after
  `Proposition 3`): cocycle dichotomy `α 0 = 0` or `α` constant for
  `f (x + y) - f x - f y = α x * α y`.

## Source correspondence

- `Cauchy_differences.tex` (`arXiv:2603.19242v1`, Section 2.1):
  - Proposition 1 (`Cauchy_differences.tex:284-298`):
    `exists_additive_of_cauchyDiff_eq_biadditive`.
  - Corollary 1 (`Cauchy_differences.tex:334-345`):
    `exists_additive_of_subsemigroup_cauchyDiff_eq_mul`.
  - Corollary 2 (`Cauchy_differences.tex:348-359`):
    `eq_zero_and_isMulAdditive_of_subsemigroup_cauchyDiff_eq_mul`.
  - Remark after Corollary 2 (`Cauchy_differences.tex:392-395`):
    `exists_additive_and_unique_extension_of_Ioi_add_cauchyDiff_eq_mul`,
    `eq_zero_and_unique_mul_extension_of_Ioi_mul_cauchyDiff_eq_mul`.
  - Corollary 3 (`Cauchy_differences.tex:401-417`): `exists_additive_of_real_cauchyDiff_eq_mul`.
  - Corollary 4 (`Cauchy_differences.tex:426-438`):
    `eq_zero_and_log_of_mulDomain_cauchyDiff_eq_mul`.
  - Corollary 5 (`Cauchy_differences.tex:447-455`): `eq_zero_of_real_mul_cauchyDiff_eq_mul`.
  - Proposition 2 (`Cauchy_differences.tex:464-483`):
    `exists_isMulAdditive_of_subgroup_cauchyDiff_eq_apply_mul`.
  - Proposition 3 (`Cauchy_differences.tex:520-544`):
    `exists_additive_of_field_cauchyDiff_eq_apply_mul`, `counterexample_prop3_unamended`.
  - Remark after Proposition 3 (`Cauchy_differences.tex:616-631`):
    `eq_zero_or_const_of_field_cauchyDiff_eq_mul_self`.

## Formalization Notes

See `README.md` (`## Formalization Notes`, Item 1: Proposition 3 sign of `γ`; Items 5, 7–8:
structural guards and `(0, +∞)` multiplicative extension).
-/

public section

namespace Papers.arxiv_2603_19242

/-! ### Proposition 1 and Corollaries 1–5 -/

section BiadditiveAndQuadratic

/-- **Proposition 1 (`Cauchy_differences.tex:284-298`)**: Let `(S, +)` be a semigroup,
`(𝔽, +, ·)` a field (`2 ≠ 0`), and `B : S → S → 𝔽` a symmetric biadditive function. If `f : S → 𝔽`
satisfies `f (x + y) - f x - f y = B x y` for all `x, y : S`, then there exists an additive
function `a : S → 𝔽` such that `f x = (2 : 𝔽)⁻¹ * B x x + a x` for all `x : S`. -/
theorem exists_additive_of_cauchyDiff_eq_biadditive {S 𝔽 : Type*} [AddSemigroup S] [Field 𝔽]
    (h2 : (2 : 𝔽) ≠ 0) {B : S → S → 𝔽} (hbi : Function.IsBiadditive B)
    (hsym : ∀ x y : S, B x y = B y x) {f : S → 𝔽}
    (hf : ∀ x y : S, Function.cauchyDiff f x y = B x y) :
    ∃ a : S → 𝔽, (∀ x y : S, a (x + y) = a x + a y) ∧
      ∀ x : S, f x = (2 : 𝔽)⁻¹ * B x x + a x := by
  have hpol : ∀ x y : S, B x y = (2 : 𝔽)⁻¹ * (B (x + y) (x + y) - B x x - B y y) := by
    intro x y
    rw [hbi.1 x y (x + y), hbi.2 x x y, hbi.2 y x y, hsym y x]
    have hsum : B x x + B x y + (B x y + B y y) - B x x - B y y = (2 : 𝔽) * B x y := by ring
    rw [hsum, inv_mul_cancel_left₀ h2]
  refine ⟨fun x ↦ f x - (2 : 𝔽)⁻¹ * B x x, fun x y ↦ ?_, fun x ↦ by ring⟩
  have hxy := hf x y
  simp only [Function.cauchyDiff_apply] at hxy
  rw [hpol x y] at hxy
  linear_combination hxy

/-- **Corollary 1 (`Cauchy_differences.tex:334-345`)**: Let `(𝔽, +, ·)` be a field (`2 ≠ 0`),
`(S, +)` a subsemigroup of `(𝔽, +)`, and `α : 𝔽`. If `f : S → 𝔽` satisfies
`f (x + y) - f x - f y = α * x * y` for all `x, y : S`, then there exists an additive function
`a : S → 𝔽` such that `f x = (α / 2) * x ^ 2 + a x` for all `x : S`. -/
theorem exists_additive_of_subsemigroup_cauchyDiff_eq_mul {𝔽 : Type*} [Field 𝔽]
    (h2 : (2 : 𝔽) ≠ 0) (S : AddSubsemigroup 𝔽) (α : 𝔽) {f : S → 𝔽}
    (hf : ∀ x y : S, f (x + y) - f x - f y = α * (x : 𝔽) * (y : 𝔽)) :
    ∃ a : S → 𝔽, (∀ x y : S, a (x + y) = a x + a y) ∧
      ∀ x : S, f x = (α / 2) * (x : 𝔽) ^ 2 + a x := by
  let B : S → S → 𝔽 := fun x y ↦ α * (x : 𝔽) * (y : 𝔽)
  have hbi : Function.IsBiadditive B :=
    ⟨fun x₁ x₂ y ↦ by dsimp [B]; ring,
     fun x y₁ y₂ ↦ by dsimp [B]; ring⟩
  have hsym : ∀ x y : S, B x y = B y x := fun x y ↦ by dsimp [B]; ring
  obtain ⟨a, ha, hrep⟩ := exists_additive_of_cauchyDiff_eq_biadditive h2 hbi hsym hf
  refine ⟨a, ha, fun x ↦ ?_⟩
  rw [hrep x]
  dsimp [B]
  ring

/-- **Corollary 2 (`Cauchy_differences.tex:348-359`)**: Let `(𝔽, +, ·)` be a field, `(S, ·)` a
nontrivial subsemigroup of `(𝔽, ·)`, and `α : 𝔽`. If `f : S → 𝔽` satisfies
`f (x * y) - f x - f y = α * x * y` for all `x, y : S`, then `α = 0` and `f` is additive on
`(S, ·)`. -/
theorem eq_zero_and_isMulAdditive_of_subsemigroup_cauchyDiff_eq_mul {𝔽 : Type*} [Field 𝔽]
    (S : Subsemigroup 𝔽) [Nontrivial S] (α : 𝔽) {f : S → 𝔽}
    (hf : ∀ x y : S, f (x * y) - f x - f y = α * (x : 𝔽) * (y : 𝔽)) :
    α = 0 ∧ IsMulAdditive f := by
  have hcocycle : ∀ x y z : S,
      α * (x : 𝔽) * (y : 𝔽) + α * ((x * y : S) : 𝔽) * (z : 𝔽) =
        α * (x : 𝔽) * ((y * z : S) : 𝔽) + α * (y : 𝔽) * (z : 𝔽) := by
    intro x y z
    have h1 := hf x y
    have h2 := hf (x * y) z
    have h3 := hf x (y * z)
    have h4 := hf y z
    rw [mul_assoc x y z] at h2
    linear_combination -h1 - h2 + h3 + h4
  have hident : ∀ x y z : S, α * (y : 𝔽) * ((x : 𝔽) - (z : 𝔽)) = 0 := by
    intro x y z
    have hc := hcocycle x y z
    change α * (x : 𝔽) * (y : 𝔽) + α * ((x : 𝔽) * (y : 𝔽)) * (z : 𝔽) =
      α * (x : 𝔽) * ((y : 𝔽) * (z : 𝔽)) + α * (y : 𝔽) * (z : 𝔽) at hc
    linear_combination hc
  obtain ⟨x, z, hxz⟩ := exists_pair_ne S
  have hxz_val : (x : 𝔽) ≠ (z : 𝔽) := fun h ↦ hxz (Subtype.ext h)
  have hy_exists : ∃ y : S, (y : 𝔽) ≠ 0 := by
    by_cases hx0 : (x : 𝔽) = 0
    · exact ⟨z, fun hz0 ↦ hxz_val (hx0.trans hz0.symm)⟩
    · exact ⟨x, hx0⟩
  obtain ⟨y, hy0⟩ := hy_exists
  have hα : α = 0 := by
    have h0 := hident x y z
    rcases mul_eq_zero.mp h0 with hαy | hdiff
    · exact (mul_eq_zero.mp hαy).resolve_right hy0
    · exact False.elim (hxz_val (sub_eq_zero.mp hdiff))
  refine ⟨hα, fun u v ↦ ?_⟩
  have huv := hf u v
  rw [hα, zero_mul, zero_mul] at huv
  linear_combination huv

/-- **Remark after Corollary 2 (`Cauchy_differences.tex:392-395`, additive `(0, +∞)`)**: If
`f : ℝ → ℝ` satisfies `f (x + y) - f x - f y = α * x * y` for all `x, y ∈ (0, +∞)`, then there
exists an additive function `a : ℝ → ℝ` on `(0, +∞)` such that `f x = (α / 2) * x ^ 2 + a x`
for all `x ∈ (0, +∞)`, and `f` extends uniquely to a solution `ft : ℝ → ℝ` on all of `ℝ`. -/
theorem exists_additive_and_unique_extension_of_Ioi_add_cauchyDiff_eq_mul (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f (x + y) - f x - f y = α * x * y) :
    (∃ a : ℝ → ℝ, (∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), a (x + y) = a x + a y) ∧
      ∀ x ∈ Set.Ioi (0 : ℝ), f x = (α / 2) * x ^ 2 + a x) ∧
    (∃! ft : ℝ → ℝ,
      (∀ x y : ℝ, ft (x + y) - ft x - ft y = α * x * y) ∧
      ∀ x ∈ Set.Ioi (0 : ℝ), ft x = f x) := by
  classical
  let S : AddSubsemigroup ℝ :=
    { carrier := Set.Ioi (0 : ℝ)
      add_mem' := fun hx hy ↦ add_pos hx hy }
  obtain ⟨a', ha', hrep'⟩ := exists_additive_of_subsemigroup_cauchyDiff_eq_mul
    (by norm_num : (2 : ℝ) ≠ 0) S α
    (f := fun x : S ↦ f x) (fun x y ↦ hf x x.2 y y.2)
  let a : ℝ → ℝ := fun x ↦ if hx : x ∈ S then a' ⟨x, hx⟩ else 0
  have ha_val : ∀ x (hx : x ∈ S), a x = a' ⟨x, hx⟩ := fun x hx ↦ by
    dsimp [a]
    split_ifs
    rfl
  have ha : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), a (x + y) = a x + a y := by
    intro x hx y hy
    rw [ha_val (x + y) (add_pos hx hy), ha_val x hx, ha_val y hy]
    exact ha' ⟨x, hx⟩ ⟨y, hy⟩
  have hrep : ∀ x ∈ Set.Ioi (0 : ℝ), f x = (α / 2) * x ^ 2 + a x := by
    intro x hx
    rw [ha_val x hx]
    exact hrep' ⟨x, hx⟩
  refine ⟨⟨a, ha, hrep⟩, ?_⟩
  let aExt : ℝ → ℝ := fun x ↦ if 0 < x then a x else if x = 0 then 0 else -a (-x)
  have haExt_pos : ∀ {x : ℝ}, 0 < x → aExt x = a x := fun hx ↦ by simp [aExt, hx]
  have haExt_zero : aExt 0 = 0 := by simp [aExt]
  have haExt_neg : ∀ x : ℝ, aExt (-x) = -aExt x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 : ¬ 0 < x := not_lt.mpr hx.le
      have h2 : x ≠ 0 := hx.ne
      have hnx : 0 < -x := neg_pos.mpr hx
      simp [aExt, h1, h2, hnx]
    · simp [aExt]
    · have h1 : ¬ 0 < -x := not_lt.mpr (neg_nonpos.mpr hx.le)
      have h2 : -x ≠ 0 := neg_ne_zero.mpr hx.ne'
      simp [aExt, hx, h1, h2]
  have haExt_add_of_pos : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, aExt (x + y) = aExt x + aExt y := by
    intro x hx y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hny : 0 < -y := neg_pos.mpr hy
      have hy_val : aExt y = -a (-y) := by
        have h := haExt_neg (-y)
        rw [neg_neg, haExt_pos hny] at h
        linarith
      rcases lt_trichotomy (x + y) 0 with hxy | hxy | hxy
      · have hnxy : 0 < -(x + y) := neg_pos.mpr hxy
        have hxy_val : aExt (x + y) = -a (-(x + y)) := by
          have h := haExt_neg (-(x + y))
          rw [neg_neg, haExt_pos hnxy] at h
          linarith
        have hsum : a (-y) = a x + a (-(x + y)) := by
          have heq : x + -(x + y) = -y := by ring
          conv_lhs => rw [← heq]
          exact ha x hx (-(x + y)) hnxy
        rw [haExt_pos hx, hy_val, hxy_val]
        linarith
      · have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy
        rw [hxy, hyx, haExt_zero, haExt_neg x, add_neg_cancel]
      · have hsum : a x = a (x + y) + a (-y) := by
          have heq : (x + y) + -y = x := by ring
          conv_lhs => rw [← heq]
          exact ha (x + y) hxy (-y) hny
        rw [haExt_pos hx, haExt_pos hxy, hy_val]
        linarith
    · rw [add_zero, haExt_zero, add_zero]
    · rw [haExt_pos (add_pos hx hy), haExt_pos hx, haExt_pos hy]
      exact ha x hx y hy
  have haExt_add : ∀ x y : ℝ, aExt (x + y) = aExt x + aExt y := by
    intro x y
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 := haExt_add_of_pos (neg_pos.mpr hx) (-y)
      have heq : -x + -y = -(x + y) := by ring
      rw [heq, haExt_neg (x + y), haExt_neg x, haExt_neg y] at h1
      linarith
    · rw [zero_add, haExt_zero, zero_add]
    · exact haExt_add_of_pos hx y
  let ft : ℝ → ℝ := fun x ↦ (α / 2) * x ^ 2 + aExt x
  have hft_eq : ∀ x y : ℝ, ft (x + y) - ft x - ft y = α * x * y := by
    intro x y
    dsimp [ft]
    rw [haExt_add x y]
    ring
  have hft_pos : ∀ x ∈ Set.Ioi (0 : ℝ), ft x = f x := by
    intro x hx
    dsimp [ft]
    rw [haExt_pos hx, hrep x hx]
  refine ⟨ft, ⟨hft_eq, hft_pos⟩, fun g ⟨hg_eq, hg_pos⟩ ↦ funext fun x ↦ ?_⟩
  have hg0 : g 0 = 0 := by
    have h0 := hg_eq 0 0
    rw [add_zero, mul_zero] at h0
    linarith
  have hft0 : ft 0 = 0 := by
    have h0 := hft_eq 0 0
    rw [add_zero, mul_zero] at h0
    linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hx
    have hg_neg := hg_eq x (-x)
    have hft_neg := hft_eq x (-x)
    rw [add_neg_cancel, hg0, hg_pos (-x) hnx] at hg_neg
    rw [add_neg_cancel, hft0, hft_pos (-x) hnx] at hft_neg
    linarith
  · exact hg0.trans hft0.symm
  · exact (hg_pos x hx).trans (hft_pos x hx).symm

/-- **Remark after Corollary 2 (`Cauchy_differences.tex:392-395`, multiplicative `(0, +∞)`)**: If
`f : ℝ → ℝ` satisfies `f (x * y) - f x - f y = α * x * y` for all `x, y ∈ (0, +∞)`, then `α = 0`,
`f (x * y) = f x + f y` for all `x, y ∈ (0, +∞)`, and `f` extends uniquely to a function
`ft : ℝ → ℝ` with `ft 0 = 0` satisfying `ft (x * y) - ft x - ft y = α * x * y` for all nonzero
`x, y : ℝ` (see `README.md` Formalization Notes Item 8). -/
theorem eq_zero_and_unique_mul_extension_of_Ioi_mul_cauchyDiff_eq_mul (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f (x * y) - f x - f y = α * x * y) :
    α = 0 ∧ (∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f (x * y) = f x + f y) ∧
    (∃! ft : ℝ → ℝ, ft 0 = 0 ∧
      (∀ x ≠ (0 : ℝ), ∀ y ≠ (0 : ℝ), ft (x * y) - ft x - ft y = α * x * y) ∧
      ∀ x ∈ Set.Ioi (0 : ℝ), ft x = f x) := by
  let S : Subsemigroup ℝ :=
    { carrier := Set.Ioi (0 : ℝ)
      mul_mem' := fun hx hy ↦ mul_pos hx hy }
  have h1 : (1 : ℝ) ∈ S := zero_lt_one
  have h2 : (2 : ℝ) ∈ S := zero_lt_two
  have hnt : Nontrivial S := ⟨⟨⟨1, h1⟩, ⟨2, h2⟩, by intro h; injection h with h'; norm_num at h'⟩⟩
  obtain ⟨hα, hadd⟩ := eq_zero_and_isMulAdditive_of_subsemigroup_cauchyDiff_eq_mul S α
    (f := fun x : S ↦ f x) (fun x y ↦ hf x x.2 y y.2)
  have hlog : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f (x * y) = f x + f y :=
    fun x hx y hy ↦ hadd ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨hα, hlog, ?_⟩
  let ft : ℝ → ℝ := fun x ↦ if x = 0 then 0 else f |x|
  have hft0 : ft 0 = 0 := by simp [ft]
  have hft_eq : ∀ x ≠ (0 : ℝ), ∀ y ≠ (0 : ℝ), ft (x * y) - ft x - ft y = α * x * y := by
    intro x hx y hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [ft, hx, hy, hxy, ↓reduceIte, abs_mul]
    rw [hlog |x| (abs_pos.mpr hx) |y| (abs_pos.mpr hy), hα, zero_mul, zero_mul]
    ring
  have hft_pos : ∀ x ∈ Set.Ioi (0 : ℝ), ft x = f x := by
    intro x hx
    simp [ft, hx.ne', abs_of_pos hx]
  refine ⟨ft, ⟨hft0, hft_eq, hft_pos⟩, fun g ⟨hg0, hg_eq, hg_pos⟩ ↦ funext fun x ↦ ?_⟩
  have hf1 : f 1 = 0 := by
    have h := hlog 1 zero_lt_one 1 zero_lt_one
    rw [mul_one] at h
    linarith
  have hg1 : g 1 = 0 := (hg_pos 1 zero_lt_one).trans hf1
  have hgn1 : g (-1) = 0 := by
    have h := hg_eq (-1) (by norm_num) (-1) (by norm_num)
    have hmul : (-1 : ℝ) * (-1) = 1 := by norm_num
    rw [hmul, hg1, hα, zero_mul, zero_mul] at h
    linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hx
    have h := hg_eq (-1) (by norm_num) (-x) hnx.ne'
    have hmul : (-1 : ℝ) * (-x) = x := by ring
    rw [hmul, hgn1, hg_pos (-x) hnx, hα, zero_mul, zero_mul] at h
    have hgx : g x = f (-x) := by linarith
    have hftx : ft x = f (-x) := by simp [ft, hx.ne, abs_of_neg hx]
    exact hgx.trans hftx.symm
  · exact hg0.trans hft0.symm
  · exact (hg_pos x hx).trans (hft_pos x hx).symm

/-- **Corollary 3 (`Cauchy_differences.tex:401-417`)**: If `f : ℝ → ℝ` satisfies
`f (x + y) - f x - f y = α * x * y` for all `x, y : ℝ`, then there exists an additive function
`a : ℝ → ℝ` such that `f x = (α / 2) * x ^ 2 + a x` for all `x : ℝ`. -/
theorem exists_additive_of_real_cauchyDiff_eq_mul (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x + y) - f x - f y = α * x * y) :
    ∃ a : ℝ → ℝ, (∀ x y : ℝ, a (x + y) = a x + a y) ∧
      ∀ x : ℝ, f x = (α / 2) * x ^ 2 + a x := by
  obtain ⟨a, ha, hrep⟩ := exists_additive_of_subsemigroup_cauchyDiff_eq_mul
    (by norm_num : (2 : ℝ) ≠ 0) (⊤ : AddSubsemigroup ℝ) α
    (f := fun x : (⊤ : AddSubsemigroup ℝ) ↦ f x) (fun x y ↦ hf x y)
  exact ⟨fun x ↦ a ⟨x, trivial⟩, fun x y ↦ ha ⟨x, trivial⟩ ⟨y, trivial⟩,
    fun x ↦ hrep ⟨x, trivial⟩⟩

/-- **Corollary 4 (`Cauchy_differences.tex:426-438`)**: For `D ∈ {ℝˣ, (0, +∞)}` and `α : ℝ`, if
`f : ℝ → ℝ` satisfies `f (x * y) - f x - f y = α * x * y` for all `x, y ∈ D`, then `α = 0` and
`f (x * y) = f x + f y` for all `x, y ∈ D`. -/
theorem eq_zero_and_log_of_mulDomain_cauchyDiff_eq_mul {D : Set ℝ}
    (hD : D = {x : ℝ | x ≠ 0} ∨ D = Set.Ioi 0) (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, ∀ y ∈ D, f (x * y) - f x - f y = α * x * y) :
    α = 0 ∧ ∀ x ∈ D, ∀ y ∈ D, f (x * y) = f x + f y := by
  let S : Subsemigroup ℝ :=
    { carrier := D
      mul_mem' := by
        intro x y hx hy
        rcases hD with rfl | rfl
        · exact mul_ne_zero hx hy
        · exact mul_pos hx hy }
  have h1 : (1 : ℝ) ∈ S := by
    rcases hD with rfl | rfl <;> simp [S]
  have h2 : (2 : ℝ) ∈ S := by
    rcases hD with rfl | rfl <;> simp [S]
  have hnt : Nontrivial S := ⟨⟨⟨1, h1⟩, ⟨2, h2⟩, by intro h; injection h with h'; norm_num at h'⟩⟩
  obtain ⟨hα, hadd⟩ := eq_zero_and_isMulAdditive_of_subsemigroup_cauchyDiff_eq_mul S α
    (f := fun x : S ↦ f x) (fun x y ↦ hf x x.2 y y.2)
  exact ⟨hα, fun x hx y hy ↦ hadd ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- **Corollary 5 (`Cauchy_differences.tex:447-455`)**: If `f : ℝ → ℝ` satisfies
`f (x * y) - f x - f y = α * x * y` for all `x, y : ℝ`, then `α = 0` and `f x = 0` for all
`x : ℝ`. -/
theorem eq_zero_of_real_mul_cauchyDiff_eq_mul (α : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x * y) - f x - f y = α * x * y) :
    α = 0 ∧ ∀ x : ℝ, f x = 0 := by
  obtain ⟨hα, hlog⟩ := eq_zero_and_log_of_mulDomain_cauchyDiff_eq_mul
    (Or.inl (rfl : {x : ℝ | x ≠ 0} = {x : ℝ | x ≠ 0})) α
    (fun x _ y _ ↦ hf x y)
  refine ⟨hα, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h00 := hf 0 0
    rw [mul_zero, hα, zero_mul, zero_mul] at h00
    linarith
  · have hx0 := hf x 0
    rw [mul_zero, hα, zero_mul, zero_mul] at hx0
    have h00 := hf 0 0
    rw [mul_zero, hα, zero_mul, zero_mul] at h00
    linarith

end BiadditiveAndQuadratic

/-! ### Propositions 2 and 3 and Remark 2 -/

section FunctionalInhomogeneities

/-- **Proposition 2 (`Cauchy_differences.tex:464-483`)**: Let `𝔽` be a field and `(S, ·)` a
subgroup of `𝔽ˣ`. If `f, α : S → 𝔽` satisfy `f (x * y) - f x - f y = α (x * y)` for all
`x, y : S`, then there exists an additive function `a : S → 𝔽` (`IsMulAdditive a`) such that
`α x = -f 1` and `f x = a x + f 1` for all `x : S`. -/
theorem exists_isMulAdditive_of_subgroup_cauchyDiff_eq_apply_mul {𝔽 : Type*} [Field 𝔽]
    (S : Subgroup 𝔽ˣ) {f α : S → 𝔽}
    (h : ∀ x y : S, f (x * y) - f x - f y = α (x * y)) :
    ∃ a : S → 𝔽, IsMulAdditive a ∧ (∀ x : S, α x = -f 1) ∧ ∀ x : S, f x = a x + f 1 := by
  have hα : ∀ x : S, α x = -f 1 := by
    intro x
    have hx1 := h x 1
    rw [mul_one] at hx1
    linear_combination -hx1
  refine ⟨fun x ↦ f x - f 1, fun x y ↦ ?_, hα, fun x ↦ by ring⟩
  have hxy := h x y
  rw [hα (x * y)] at hxy
  linear_combination hxy

/-- Auxiliary algebraic lemma for **Proposition 3**: if `g : 𝔽 → 𝔽` on a field (`2 ≠ 0`) is a
symmetric additive two-cocycle satisfying `g (x * y) x = g x y` for all `x, y : 𝔽`, then `g = 0`.
-/
private lemma eq_zero_of_isAddTwoCocycle_of_mul_left {𝔽 : Type*} [Field 𝔽] (h2 : (2 : 𝔽) ≠ 0)
    {a : 𝔽 → 𝔽} (ha0 : a 0 = 0)
    (ha_quad : ∀ x y z : 𝔽, a (x * y) + a (x * z + y * z) = a (x * y + x * z) + a (y * z))
    (hmul : ∀ x y : 𝔽, Function.cauchyDiff a (x * y) x = Function.cauchyDiff a x y)
    (x y : 𝔽) : Function.cauchyDiff a x y = 0 := by
  let g : 𝔽 → 𝔽 → 𝔽 := Function.cauchyDiff a
  have hcoc : Function.IsAddTwoCocycle g := Function.isAddTwoCocycle_cauchyDiff a
  have hsym : ∀ u v : 𝔽, g u v = g v u := Function.cauchyDiff_comm a
  have hg00 : g 0 0 = 0 := by simp [g, ha0]
  have h4w : ∀ w : 𝔽, g (4 * w) 1 = g w 1 := by
    intro w
    have hq := ha_quad (2⁻¹) (2 * w) 2
    have e1 : (2 : 𝔽)⁻¹ * (2 * w) = w := by field_simp [h2]
    have e2 : (2 : 𝔽)⁻¹ * 2 + 2 * w * 2 = 4 * w + 1 := by
      rw [inv_mul_cancel₀ h2]
      ring
    have e3 : w + (2 : 𝔽)⁻¹ * 2 = w + 1 := by
      rw [inv_mul_cancel₀ h2]
    have e4 : 2 * w * 2 = 4 * w := by ring
    rw [e1, e2, e3, e4] at hq
    simp only [g, Function.cauchyDiff_apply] at hq ⊢
    linear_combination hq
  have hmul' : ∀ u v : 𝔽, g u v = g u (u * v) := fun u v ↦ (hmul u v).symm.trans (hsym (u * v) u)
  have h0_left : ∀ v : 𝔽, g 0 v = 0 := fun v ↦ by
    rw [hmul' 0 v, zero_mul, hg00]
  have h0_right : ∀ u : 𝔽, g u 0 = 0 := fun u ↦ by
    rw [hsym u 0, h0_left u]
  have h1_diag : ∀ u : 𝔽, g 1 u = g u u := fun u ↦
    (hsym 1 u).trans (by simpa [g, mul_one] using (hmul u 1).symm)
  have hshift1 : ∀ u v : 𝔽, g 1 (u + v) + g u v = g 1 (u + v + u * v) + g (u + v) (u * v) := by
    intro u v
    have hI := hcoc 1 u v
    have hII := hcoc 1 u (v + u * v)
    have hleft : g (1 + u) v = g (1 + u) (v + u * v) := by
      have h := hmul' (1 + u) v
      have hring : (1 + u) * v = v + u * v := by ring
      rwa [hring] at h
    have huv_coc := hcoc u v (u * v)
    have hvu_eq : g v (u * v) = g u v := by
      rw [mul_comm u v, ← hmul' v u, hsym v u]
    have huv_step : g u (v + u * v) = g (u + v) (u * v) := by
      linear_combination -huv_coc - hvu_eq
    have hadd_assoc : u + (v + u * v) = u + v + u * v := by ring
    rw [hadd_assoc, huv_step] at hII
    linear_combination -hI + hII + hleft
  have hquad : ∀ u v : 𝔽, g u v = g (1 + u + v) (u * v) := by
    intro u v
    have h1 := hshift1 u v
    have h2' := hcoc 1 (u + v) (u * v)
    have h1uv : 1 + (u + v) = 1 + u + v := by ring
    rw [h1uv] at h2'
    linear_combination h1 - h2'
  have hzero_sum : ∀ u : 𝔽, g u (-1 - u) = 0 := fun u ↦ by
    rw [hquad u (-1 - u)]
    have h0 : 1 + u + (-1 - u) = 0 := by ring
    rw [h0, h0_left]
  have hneg12 : g 1 (-2) = 0 := by
    have h := hzero_sum 1
    have h2eq : (-1 - (1 : 𝔽)) = -2 := by ring
    rwa [h2eq] at h
  have hneg21 : g (-2) 1 = 0 := by
    rw [hsym (-2) 1, hneg12]
  have hneg_sym : ∀ u : 𝔽, g u 1 = g (-2 - u) 1 := by
    intro u
    have hc := hcoc u 1 (-2 - u)
    have h1 : g (u + 1) (-2 - u) = 0 := by
      have h := hzero_sum (u + 1)
      have heq : -1 - (u + 1) = -2 - u := by ring
      rwa [heq] at h
    have h2' : g u (1 + (-2 - u)) = 0 := by
      have h := hzero_sum u
      have heq : 1 + (-2 - u) = -1 - u := by ring
      rw [heq]
      exact h
    rw [h1, h2', hsym 1 (-2 - u)] at hc
    linear_combination hc
  have h2_eq0 : ∀ u : 𝔽, g 2 u = g (1 + u) 1 + g u 1 - g 1 1 := by
    intro u
    have hc := hcoc 1 1 u
    have h11' : (1 : 𝔽) + 1 = 2 := by ring
    rw [h11', hsym 1 (1 + u), hsym 1 u] at hc
    linear_combination hc
  have hdouble : ∀ u : 𝔽, g (u + 1) 1 + g u 1 = g (2 * u + 1) 1 + g (2 * u) 1 := by
    intro u
    have h1 := h2_eq0 u
    have h2' := h2_eq0 (2 * u)
    have h2u : g 2 (2 * u) = g 2 u := (hmul' 2 u).symm
    have hcomm : 1 + 2 * u = 2 * u + 1 := by ring
    rw [add_comm 1 u] at h1
    rw [hcomm] at h2'
    linear_combination h2' - h1 - h2u
  have h41 : g 4 1 = 0 := by
    have h := hdouble (-3)
    have e1 : (-3 : 𝔽) + 1 = -2 := by ring
    have e2 : 2 * (-3 : 𝔽) + 1 = -5 := by ring
    have e3 : 2 * (-3 : 𝔽) = -6 := by ring
    rw [e1, e2, e3, hneg21] at h
    have hs3 : g (-3) 1 = g 1 1 := by
      have := (hneg_sym 1).symm
      have e : -2 - (1 : 𝔽) = -3 := by ring
      rwa [e] at this
    have hs5 : g (-5) 1 = g 3 1 := by
      have := (hneg_sym 3).symm
      have e : -2 - (3 : 𝔽) = -5 := by ring
      rwa [e] at this
    have hs6 : g (-6) 1 = g 4 1 := by
      have := (hneg_sym 4).symm
      have e : -2 - (4 : 𝔽) = -6 := by ring
      rwa [e] at this
    have hs31 : g 3 1 = g 1 1 := by
      have := hquad 1 1
      have e : 1 + (1 : 𝔽) + 1 = 3 := by ring
      rw [e, mul_one] at this
      exact this.symm
    rw [hs3, hs5, hs6, hs31] at h
    linear_combination -h
  have h11 : g 1 1 = 0 := by
    have h := h4w 1
    rw [mul_one, h41] at h
    exact h.symm
  have h31 : g 3 1 = 0 := by
    have h := hquad 1 1
    have e : 1 + (1 : 𝔽) + 1 = 3 := by ring
    rw [e, mul_one, h11] at h
    exact h.symm
  have hs3 : g (-3) 1 = 0 := by
    have := (hneg_sym 1).symm
    have e : -2 - (1 : 𝔽) = -3 := by ring
    rw [e, h11] at this
    exact this
  have hs5 : g (-5) 1 = 0 := by
    have := (hneg_sym 3).symm
    have e : -2 - (3 : 𝔽) = -5 := by ring
    rw [e, h31] at this
    exact this
  have hneg41 : g (-4) 1 = g 2 1 := by
    have := (hneg_sym 2).symm
    have e : -2 - (2 : 𝔽) = -4 := by ring
    rwa [e] at this
  have h51 : g 5 1 = g 2 1 := by
    have h := hdouble 2
    have e1 : (2 : 𝔽) + 1 = 3 := by ring
    have e2 : 2 * (2 : 𝔽) + 1 = 5 := by ring
    have e3 : 2 * (2 : 𝔽) = 4 := by ring
    rw [e1, e2, e3, h31, h41] at h
    linear_combination -h
  have h61 : g 6 1 = 0 := by
    have h := hneg_sym 6
    have e1 : -2 - (6 : 𝔽) = 4 * (-2) := by ring
    rw [e1, h4w (-2), hneg21] at h
    exact h
  have h71 : g 7 1 = 0 := by
    have h := hdouble 3
    have e1 : (3 : 𝔽) + 1 = 4 := by ring
    have e2 : 2 * (3 : 𝔽) + 1 = 7 := by ring
    have e3 : 2 * (3 : 𝔽) = 6 := by ring
    rw [e1, e2, e3, h41, h31, h61] at h
    linear_combination -h
  have h81 : g 8 1 = g 2 1 := by
    have h := h4w 2
    have e : (4 : 𝔽) * 2 = 8 := by ring
    rwa [e] at h
  have h91 : g 9 1 = 0 := by
    have h := hdouble 4
    have e1 : (4 : 𝔽) + 1 = 5 := by ring
    have e2 : 2 * (4 : 𝔽) + 1 = 9 := by ring
    have e3 : 2 * (4 : 𝔽) = 8 := by ring
    rw [e1, e2, e3, h51, h41, h81] at h
    linear_combination -h
  have h10_1 : g 10 1 = 0 := by
    have h := hneg_sym 10
    have e1 : -2 - (10 : 𝔽) = 4 * (-3) := by ring
    rw [e1, h4w (-3), hs3] at h
    exact h
  have h11_1 : g 11 1 = g 2 1 := by
    have h := hdouble 5
    have e1 : (5 : 𝔽) + 1 = 6 := by ring
    have e2 : 2 * (5 : 𝔽) + 1 = 11 := by ring
    have e3 : 2 * (5 : 𝔽) = 10 := by ring
    rw [e1, e2, e3, h61, h51, h10_1] at h
    linear_combination -h
  have h12_1 : g 12 1 = 0 := by
    have h := h4w 3
    have e : (4 : 𝔽) * 3 = 12 := by ring
    rw [e, h31] at h
    exact h
  have h13_1 : g 13 1 = 0 := by
    have h := hdouble 6
    have e1 : (6 : 𝔽) + 1 = 7 := by ring
    have e2 : 2 * (6 : 𝔽) + 1 = 13 := by ring
    have e3 : 2 * (6 : 𝔽) = 12 := by ring
    rw [e1, e2, e3, h71, h61, h12_1] at h
    linear_combination -h
  have h14_1 : g 14 1 = g 2 1 := by
    have h := hneg_sym 14
    have e1 : -2 - (14 : 𝔽) = 4 * (-4) := by ring
    rw [e1, h4w (-4), hneg41] at h
    exact h
  have h15_1 : g 15 1 = 0 := by
    have h := hdouble 7
    have e1 : (7 : 𝔽) + 1 = 8 := by ring
    have e2 : 2 * (7 : 𝔽) + 1 = 15 := by ring
    have e3 : 2 * (7 : 𝔽) = 14 := by ring
    rw [e1, e2, e3, h81, h71, h14_1] at h
    linear_combination -h
  have h16_1 : g 16 1 = 0 := by
    have h := h4w 4
    have e : (4 : 𝔽) * 4 = 16 := by ring
    rw [e, h41] at h
    exact h
  have h17_1 : g 17 1 = g 2 1 := by
    have h := hdouble 8
    have e1 : (8 : 𝔽) + 1 = 9 := by ring
    have e2 : 2 * (8 : 𝔽) + 1 = 17 := by ring
    have e3 : 2 * (8 : 𝔽) = 16 := by ring
    rw [e1, e2, e3, h91, h81, h16_1] at h
    linear_combination -h
  have h18_1 : g 18 1 = 0 := by
    have h := hneg_sym 18
    have e1 : -2 - (18 : 𝔽) = 4 * (-5) := by ring
    rw [e1, h4w (-5), hs5] at h
    exact h
  have h19_1 : g 19 1 = 0 := by
    have h := hdouble 9
    have e1 : (9 : 𝔽) + 1 = 10 := by ring
    have e2 : 2 * (9 : 𝔽) + 1 = 19 := by ring
    have e3 : 2 * (9 : 𝔽) = 18 := by ring
    rw [e1, e2, e3, h10_1, h91, h18_1] at h
    linear_combination -h
  have ha2 : a 2 = 2 * a 1 := by
    have h := h11; simp only [g, Function.cauchyDiff_apply] at h
    have e2 : (1 : 𝔽) + 1 = 2 := by ring
    rw [e2] at h; linear_combination h
  have ha3 : a 3 = g 2 1 + 3 * a 1 := by
    have h : g 2 1 = a 3 - a 2 - a 1 := by simp [g, Function.cauchyDiff_apply]; ring
    linear_combination -h + ha2
  have ha4 : a 4 = g 2 1 + 4 * a 1 := by
    have h := h31; simp only [g, Function.cauchyDiff_apply] at h
    have e : (3 : 𝔽) + 1 = 4 := by ring
    rw [e] at h; linear_combination h + ha3
  have e21 : (2 : 𝔽) + 1 = 3 := by ring
  have h21 : g 2 1 = 0 := by
    by_cases h3 : (3 : 𝔽) ≠ 0
    · have ha5 : a 5 = g 2 1 + 5 * a 1 := by
        have h := h41; simp only [g, Function.cauchyDiff_apply] at h
        have e : (4 : 𝔽) + 1 = 5 := by ring
        rw [e] at h; linear_combination h + ha4
      have ha6 : a 6 = 2 * g 2 1 + 6 * a 1 := by
        have h := h51; simp only [g, Function.cauchyDiff_apply] at h
        have e : (5 : 𝔽) + 1 = 6 := by ring
        rw [e, e21, ha3, ha2] at h; linear_combination h + ha5
      have ha7 : a 7 = 2 * g 2 1 + 7 * a 1 := by
        have h := h61; simp only [g, Function.cauchyDiff_apply] at h
        have e : (6 : 𝔽) + 1 = 7 := by ring
        rw [e] at h; linear_combination h + ha6
      have ha8 : a 8 = 2 * g 2 1 + 8 * a 1 := by
        have h := h71; simp only [g, Function.cauchyDiff_apply] at h
        have e : (7 : 𝔽) + 1 = 8 := by ring
        rw [e] at h; linear_combination h + ha7
      have ha9 : a 9 = 3 * g 2 1 + 9 * a 1 := by
        have h := h81; simp only [g, Function.cauchyDiff_apply] at h
        have e : (8 : 𝔽) + 1 = 9 := by ring
        rw [e, e21, ha3, ha2] at h; linear_combination h + ha8
      have ha10 : a 10 = 3 * g 2 1 + 10 * a 1 := by
        have h := h91; simp only [g, Function.cauchyDiff_apply] at h
        have e : (9 : 𝔽) + 1 = 10 := by ring
        rw [e] at h; linear_combination h + ha9
      have ha11 : a 11 = 3 * g 2 1 + 11 * a 1 := by
        have h := h10_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (10 : 𝔽) + 1 = 11 := by ring
        rw [e] at h; linear_combination h + ha10
      have ha12 : a 12 = 4 * g 2 1 + 12 * a 1 := by
        have h := h11_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (11 : 𝔽) + 1 = 12 := by ring
        rw [e, e21, ha3, ha2] at h; linear_combination h + ha11
      have ha13 : a 13 = 4 * g 2 1 + 13 * a 1 := by
        have h := h12_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (12 : 𝔽) + 1 = 13 := by ring
        rw [e] at h; linear_combination h + ha12
      have ha14 : a 14 = 4 * g 2 1 + 14 * a 1 := by
        have h := h13_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (13 : 𝔽) + 1 = 14 := by ring
        rw [e] at h; linear_combination h + ha13
      have ha15 : a 15 = 5 * g 2 1 + 15 * a 1 := by
        have h := h14_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (14 : 𝔽) + 1 = 15 := by ring
        rw [e, e21, ha3, ha2] at h; linear_combination h + ha14
      have ha16 : a 16 = 5 * g 2 1 + 16 * a 1 := by
        have h := h15_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (15 : 𝔽) + 1 = 16 := by ring
        rw [e] at h; linear_combination h + ha15
      have ha17 : a 17 = 5 * g 2 1 + 17 * a 1 := by
        have h := h16_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (16 : 𝔽) + 1 = 17 := by ring
        rw [e] at h; linear_combination h + ha16
      have ha18 : a 18 = 6 * g 2 1 + 18 * a 1 := by
        have h := h17_1
        have e : (17 : 𝔽) + 1 = 18 := by ring
        have h17 : g 17 1 = a 18 - a 17 - a 1 := by simp only [g, Function.cauchyDiff_apply, e]
        rw [h17] at h; linear_combination h + ha17
      have ha19 : a 19 = 6 * g 2 1 + 19 * a 1 := by
        have h := h18_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (18 : 𝔽) + 1 = 19 := by ring
        rw [e] at h; linear_combination h + ha18
      have ha20 : a 20 = 6 * g 2 1 + 20 * a 1 := by
        have h := h19_1; simp only [g, Function.cauchyDiff_apply] at h
        have e : (19 : 𝔽) + 1 = 20 := by ring
        rw [e] at h; linear_combination h + ha19
      have hq1 := ha_quad (3⁻¹) (3⁻¹) 6
      have h9eq : (9 : 𝔽) = 3 * 3 := by ring
      have e1 : (3 : 𝔽)⁻¹ * (3 : 𝔽)⁻¹ = 9⁻¹ := by rw [h9eq, mul_inv]
      have e4 : (3 : 𝔽)⁻¹ * 6 = 2 := by
        have h6 : (6 : 𝔽) = 3 * 2 := by ring
        rw [h6, inv_mul_cancel_left₀ h3]
      have e2 : (3 : 𝔽)⁻¹ * 6 + (3 : 𝔽)⁻¹ * 6 = 4 := by rw [e4]; ring
      have e3 : (3 : 𝔽)⁻¹ * (3 : 𝔽)⁻¹ + (3 : 𝔽)⁻¹ * 6 = 9⁻¹ + 2 := by rw [e1, e4]
      rw [e3, e1, e2, e4] at hq1
      have hq2 := ha_quad (9⁻¹) 1 18
      have h9 : (9 : 𝔽) ≠ 0 := by rw [h9eq]; exact mul_ne_zero h3 h3
      have f1 : (9 : 𝔽)⁻¹ * 1 = 9⁻¹ := mul_one _
      have f5 : (9 : 𝔽)⁻¹ * 18 = 2 := by
        have h18 : (18 : 𝔽) = 9 * 2 := by ring
        rw [h18, inv_mul_cancel_left₀ h9]
      have f2 : (9 : 𝔽)⁻¹ * 18 + 1 * 18 = 20 := by rw [f5]; ring
      have f3 : (9 : 𝔽)⁻¹ * 1 + (9 : 𝔽)⁻¹ * 18 = 9⁻¹ + 2 := by rw [f1, f5]
      have f4 : (1 : 𝔽) * 18 = 18 := one_mul _
      rw [f3, f1, f2, f4] at hq2
      linear_combination hq1 - hq2 + ha20 + ha2 - ha18 - ha4
    · push Not at h3
      have hg21 : g 2 1 = a 3 - a 2 - a 1 := by
        simp only [g, Function.cauchyDiff_apply, e21]
      rw [h3, ha0] at hg21
      linear_combination hg21 - ha2 - a 1 * h3
  have hn11_0 : g (-1) 1 = 0 := by
    have h := hdouble (-2)
    have e1 : (-2 : 𝔽) + 1 = -1 := by ring
    have e2 : 2 * (-2 : 𝔽) + 1 = -3 := by ring
    have e3 : 2 * (-2 : 𝔽) = -4 := by ring
    rw [e1, e2, e3, hneg21, add_zero, hs3, zero_add, hneg41, h21] at h
    exact h
  have hstep1 : ∀ z : 𝔽, g (z - 1) 1 = -g (-1) z := by
    intro z
    have hc := hcoc (-1) 1 (z - 1)
    have e1 : (-1 : 𝔽) + 1 = 0 := by ring
    have e2 : (1 : 𝔽) + (z - 1) = z := by ring
    rw [e1, e2, h0_left, hn11_0, add_zero, hsym 1 (z - 1)] at hc
    linear_combination -hc
  have hsq_rel : ∀ z : 𝔽, g (z - 1) 1 = -g (-z ^ 2) 1 := by
    intro z
    have hq := hquad z (-z)
    have e1 : 1 + z + -z = 1 := by ring
    have e2 : z * -z = -z ^ 2 := by ring
    rw [e1, e2, hsym 1 (-z ^ 2)] at hq
    have hm := hmul' z (-1)
    rw [mul_neg_one, hsym z (-1)] at hm
    rw [← hm] at hq
    rw [hstep1 z]
    linear_combination -hq
  have hneg_shift : ∀ z : 𝔽, g (-z - 1) 1 = g (z - 1) 1 := by
    intro z
    rw [hsq_rel (-z), hsq_rel z]
    have e : -(-z) ^ 2 = -z ^ 2 := by ring
    rw [e]
  have hneg_sub2 : ∀ z : 𝔽, g (-z) 1 = g (z - 2) 1 := by
    intro z
    have h := hneg_shift (1 - z)
    have e1 : -(1 - z) - 1 = z - 2 := by ring
    have e2 : (1 - z) - 1 = -z := by ring
    rw [e1, e2] at h
    exact h.symm
  have h1_all : ∀ z : 𝔽, g z 1 = 0 := by
    have hmul_g : ∀ u v : 𝔽, g (u * v) u = g u v := hmul
    have hg_eq_shift : ∀ u v : 𝔽, g (u * v + u) v = g (u * v) (u + v) := by
      intro u v
      have hc := hcoc (u * v) u v
      rw [hmul_g u v] at hc
      linear_combination hc
    have hneg_diag : ∀ z : 𝔽, g (-z) z = -g (z - 1) 1 := by
      intro z
      have h1 := hg_eq_shift (-z) (-1)
      have e1 : -z * -1 + -z = 0 := by ring
      have e2 : -z * -1 = z := by ring
      have e3 : -z + -1 = -z - 1 := by ring
      rw [e1, e2, e3, h0_left, hsym z (-z - 1)] at h1
      have hc := hcoc (-1) (-z) z
      have e4 : -1 + -z = -z - 1 := by ring
      rw [e4, neg_add_cancel, h0_right, ← h1, zero_add, zero_add] at hc
      have hs := hstep1 (-z)
      rw [hneg_shift z] at hs
      linear_combination -hc + hs
    have hneg2_u : ∀ u : 𝔽, g (-2) u = g (-1) u - g (-u) 1 := by
      intro u
      have hc := hcoc 1 (-2) u
      have e1 : (1 : 𝔽) + (-2) = -1 := by ring
      have e2 : (-2 : 𝔽) + u = u - 2 := by ring
      rw [e1, e2, hneg12, add_zero, hsym 1 (u - 2), ← hneg_sub2 u] at hc
      linear_combination -hc
    have h2w_negw : ∀ w : 𝔽, g (2 * w) (-w) = -g w 1 - g (w - 1) 1 := by
      intro w
      have hm := hmul' (-w) (-2)
      have e : (-w) * (-2) = 2 * w := by ring
      rw [e] at hm
      rw [hsym (2 * w) (-w), ← hm, hsym (-w) (-2), hneg2_u (-w)]
      have hnn : g (- -w) 1 = g w 1 := by rw [neg_neg]
      have hs := hstep1 (-w)
      rw [hneg_shift w] at hs
      rw [hnn]
      linear_combination hs
    have h2wm1_lin : ∀ w : 𝔽, g (2 * w - 1) 1 = 2 * g (w - 1) 1 + g w 1 + g (w - 2) 1 := by
      intro w
      have hc := hcoc (2 * w) (-w) (-w)
      have e1 : 2 * w + -w = w := by ring
      have e2 : -w + -w = -(2 * w) := by ring
      rw [e1, e2, hsym w (-w), hneg_diag w, h2w_negw w, hsym (2 * w) (-(2 * w)),
        hneg_diag (2 * w), ← h1_diag (-w), hsym 1 (-w), hneg_sub2 w] at hc
      linear_combination hc
    have h2m2 : ∀ w : 𝔽, g (2 * w - 2) 1 = -g (w - 1) 1 - g (w - 2) 1 := by
      intro w
      have hd1 := hdouble (w - 1)
      have e1 : w - 1 + 1 = w := by ring
      have e2 : 2 * (w - 1) + 1 = 2 * w - 1 := by ring
      have e3 : 2 * (w - 1) = 2 * w - 2 := by ring
      rw [e1, e2, e3, h2wm1_lin w] at hd1
      linear_combination -hd1
    have h2u_lin : ∀ u : 𝔽, g (2 * u) 1 = -g u 1 - g (u - 1) 1 := by
      intro u
      have h := h2m2 (u + 1)
      have e1 : 2 * (u + 1) - 2 = 2 * u := by ring
      have e2 : u + 1 - 1 = u := by ring
      have e3 : u + 1 - 2 = u - 1 := by ring
      rw [e1, e2, e3] at h
      exact h
    have h2m2_eq : ∀ w : 𝔽, g (2 * w - 2) 1 = g w 1 := by
      intro w
      have h4 := h4w w
      have h2_2w := h2u_lin (2 * w)
      have e4 : 2 * (2 * w) = 4 * w := by ring
      rw [e4, h4, h2u_lin w, h2wm1_lin w] at h2_2w
      have hm := h2m2 w
      linear_combination -h2_2w + hm
    have h2z_succ : ∀ z : 𝔽, g (2 * z) 1 = g (z + 1) 1 := by
      intro z
      have h := h2m2_eq (z + 1)
      have e : 2 * (z + 1) - 2 = 2 * z := by ring
      rwa [e] at h
    have hsucc_lin : ∀ z : 𝔽, g (z + 1) 1 = -g z 1 - g (z - 1) 1 := fun z ↦
      (h2z_succ z).symm.trans (h2u_lin z)
    have h2wm1 : ∀ w : 𝔽, g (2 * w - 1) 1 = g (w - 1) 1 := by
      intro w
      have h1 := h2wm1_lin w
      have h2' := hsucc_lin (w - 1)
      have e : w - 1 + 1 = w := by ring
      have e2 : w - 1 - 1 = w - 2 := by ring
      rw [e, e2] at h2'
      linear_combination h1 + h2'
    have hneg_succ : ∀ z : 𝔽, g (-z) 1 = g (z + 1) 1 := by
      intro z
      have h := hsucc_lin (-z - 1)
      have e1 : -z - 1 + 1 = -z := by ring
      have e2 : -z - 1 - 1 = -z - 2 := by ring
      have e3 : -z - 2 = -2 - z := by ring
      rw [e1, e2, e3, hneg_shift z, ← hneg_sym z] at h
      rw [hsucc_lin z]
      linear_combination h
    have hper3 : ∀ z : 𝔽, g (z + 1) 1 = g (z - 2) 1 := fun z ↦
      (hneg_succ z).symm.trans (hneg_sub2 z)
    have hzz : ∀ z : 𝔽, g z z = g z 1 := fun z ↦ (h1_diag z).symm.trans (hsym 1 z)
    have hzm1 : ∀ z : 𝔽, g z (z - 1) = g z 1 := by
      intro z
      have hc := hcoc z (z - 1) 1
      have e1 : z + (z - 1) = 2 * z - 1 := by ring
      have e2 : z - 1 + 1 = z := by ring
      rw [e1, e2, h2wm1 z, hzz z] at hc
      linear_combination hc
    have hzp1 : ∀ z : 𝔽, g z (z + 1) = g (z + 1) 1 := by
      intro z
      have h := hzm1 (z + 1)
      have e : z + 1 - 1 = z := by ring
      rw [e, hsym (z + 1) z] at h
      exact h
    have h2_eq_neg : ∀ w : 𝔽, g 2 w = -g (w - 1) 1 := by
      intro w
      have h := h2_eq0 w
      have hs := hsucc_lin w
      rw [add_comm 1 w, h11, sub_zero] at h
      linear_combination h + hs
    have ha_2v : ∀ v : 𝔽, a (2 * v) = 2 * a v + g v 1 := by
      intro v
      have hq := ha_quad v 1 1
      have e1 : v * 1 = v := mul_one _
      have e2 : v * 1 + 1 * 1 = v + 1 := by ring
      have e3 : v * 1 + v * 1 = 2 * v := by ring
      have e4 : (1 : 𝔽) * 1 = 1 := one_mul _
      rw [e2, e3, e1, e4] at hq
      have hg1 : g v 1 = a (v + 1) - a v - a 1 := by simp [g, Function.cauchyDiff_apply]
      linear_combination -hq - hg1
    have ha_3v : ∀ v : 𝔽, a (3 * v) = 3 * a v + g v 1 - g (v - 1) 1 := by
      intro v
      have hq := ha_quad v 2 1
      have e1 : v * 2 = 2 * v := by ring
      have e2 : v * 1 + 2 * 1 = v + 2 := by ring
      have e3 : v * 2 + v * 1 = 3 * v := by ring
      have e4 : (2 : 𝔽) * 1 = 2 := mul_one _
      rw [e2, e3, e1, e4, ha_2v v, ha2] at hq
      have hg2 : g 2 v = a (v + 2) - a v - a 2 := by
        rw [hsym 2 v]; simp [g, Function.cauchyDiff_apply]
      rw [ha2, h2_eq_neg v] at hg2
      linear_combination -hq - hg2
    intro z
    by_cases h3 : (3 : 𝔽) ≠ 0
    · have h3v : ∀ v : 𝔽, g (3 * v) 1 = 0 := by
        intro v
        have hq := ha_quad (3 * v) 1 1
        have e1 : 3 * v * 1 = 3 * v := mul_one _
        have e2 : 3 * v * 1 + 1 * 1 = 3 * v + 1 := by ring
        have e3 : 3 * v * 1 + 3 * v * 1 = 6 * v := by ring
        have e4 : (1 : 𝔽) * 1 = 1 := one_mul _
        rw [e2, e3, e1, e4] at hq
        have ha6v : a (6 * v) = 6 * a v + 2 * g v 1 - 2 * g (v - 1) 1 := by
          have h := ha_3v (2 * v)
          have e6 : 3 * (2 * v) = 6 * v := by ring
          rw [e6, ha_2v v, h2z_succ v, hsucc_lin v, h2wm1 v] at h
          linear_combination h
        have hg3 : g (3 * v) 1 = a (3 * v + 1) - a (3 * v) - a 1 := by
          simp [g, Function.cauchyDiff_apply]
        rw [ha_3v v] at hq hg3
        rw [ha6v] at hq
        linear_combination hq + hg3
      have h := h3v (3⁻¹ * z)
      have e : 3 * (3⁻¹ * z) = z := by field_simp [h3]
      rwa [e] at h
    · push Not at h3
      have ha_neg : ∀ w : 𝔽, a (-w) = g (w - 1) 1 - a w := by
        intro w
        have h := hneg_diag w
        have e : w - 1 + 1 = w := by ring
        simp only [g, Function.cauchyDiff_apply, e] at h ⊢
        rw [neg_add_cancel, ha0] at h
        linear_combination -h
      have hstep_mod3 : ∀ w : 𝔽, g w 1 = g (w - 1) 1 := by
        intro w
        have h := ha_2v w
        have e2w : 2 * w = -w := by linear_combination w * h3
        rw [e2w, ha_neg w] at h
        linear_combination -h - a w * h3
      have hsq_mod3 : ∀ w : 𝔽, g (w ^ 2) 1 = -g w 1 := by
        intro w
        have hq := hsq_rel w
        rw [hneg_succ (w ^ 2)] at hq
        have h1 := hstep_mod3 (w ^ 2 + 1)
        rw [add_sub_cancel_right] at h1
        rw [h1, ← hstep_mod3 w] at hq
        linear_combination hq
      have hn1_mod3 : ∀ w : 𝔽, g w (-1) = -g w 1 := by
        intro w
        have hc := hcoc w (-1) 1
        have hn11 : g (-1) 1 = 0 := by
          have h := hstep_mod3 0
          rw [zero_sub, h0_left] at h
          exact h.symm
        rw [neg_add_cancel, h0_right, ← sub_eq_add_neg, ← hstep_mod3 w, hn11, zero_add] at hc
        linear_combination hc
      have hq := ha_quad (z + 1) (z - 1) 1
      have e1 : (z + 1) * (z - 1) = z ^ 2 - 1 := by ring
      have e2 : (z + 1) * 1 + (z - 1) * 1 = -z := by linear_combination z * h3
      have e3 : (z + 1) * (z - 1) + (z + 1) * 1 = z ^ 2 + z := by ring
      have e4 : (z - 1) * 1 = z - 1 := mul_one _
      rw [e3, e1, e2, e4] at hq
      have ha_zm1 : a (z - 1) = a z - g z 1 - a 1 := by
        have h : g (z - 1) 1 = a z - a (z - 1) - a 1 := by
          have e : z - 1 + 1 = z := by ring
          simp only [g, Function.cauchyDiff_apply, e]
        rw [← hstep_mod3 z] at h
        linear_combination h
      have ha_sq_m1 : a (z ^ 2 - 1) = a (z ^ 2) - a 1 + g z 1 := by
        have h : g (z ^ 2) (-1) = a (z ^ 2 - 1) - a (z ^ 2) - a (-1) := by
          simp only [g, Function.cauchyDiff_apply]; ring_nf
        rw [hn1_mod3 (z ^ 2), hsq_mod3 z, ha_neg 1, sub_self, h0_left, zero_sub] at h
        linear_combination -h
      have ha_sq_pz : a (z ^ 2 + z) = a (z ^ 2) + a z + g z 1 := by
        have h : g (z ^ 2) z = a (z ^ 2 + z) - a (z ^ 2) - a z := by
          simp only [g, Function.cauchyDiff_apply]
        have hm := hmul' z z
        rw [← sq] at hm
        rw [hsym (z ^ 2) z, ← hm, hzz z] at h
        linear_combination -h
      rw [ha_sq_m1, ha_neg z, ha_sq_pz, ha_zm1, ← hstep_mod3 z] at hq
      have h2g : (2 : 𝔽) * g z 1 = 0 := by linear_combination hq + a z * h3
      exact (mul_eq_zero.mp h2g).resolve_left h2
  have hstep_y : ∀ u v : 𝔽, g u (v + 1) = g u v := by
    intro u v
    have hc := hcoc u v 1
    rw [h1_all (u + v), h1_all v, zero_add, add_zero] at hc
    exact hc.symm
  have hstep_x : ∀ u v : 𝔽, g (u + 1) v = g u v := fun u v ↦ by
    rw [hsym (u + 1) v, hstep_y v u, hsym v u]
  have hsub_y : ∀ u v : 𝔽, g u (v - 1) = g u v := by
    intro u v
    have h := hstep_y u (v - 1)
    have e : v - 1 + 1 = v := by ring
    rw [e] at h
    exact h.symm
  have hneg_y : ∀ u v : 𝔽, g u (-v) = -g u v := by
    have hmul_g : ∀ u v : 𝔽, g (u * v) u = g u v := hmul
    intro u v
    by_cases hv0 : v = 0
    · subst hv0; simp [h0_right u]
    · have hxw : ∀ w : 𝔽, g (v * w) (-v) = -g v w := by
        intro w
        have hc := hcoc (v * (w - 1)) v (-v)
        have e1 : v * (w - 1) + v = v * w := by ring
        have hvv : g v (-v) = 0 := by
          have hm := hmul' v (-1)
          rw [mul_neg_one, hsym v (-1)] at hm
          have hs := hstep1 v
          rw [h1_all (v - 1)] at hs
          rw [← hm]
          linear_combination hs
        rw [e1, add_neg_cancel, h0_right, zero_add, hvv, hmul_g v (w - 1), hsub_y v w] at hc
        linear_combination hc
      have h := hxw (v⁻¹ * u)
      have e : v * (v⁻¹ * u) = u := by field_simp [hv0]
      rw [hmul' v (v⁻¹ * u), e, hsym v u] at h
      exact h
  have hneg_x : ∀ u v : 𝔽, g (-u) v = -g u v := fun u v ↦ by
    rw [hsym (-u) v, hneg_y v u, hsym v u]
  have hc_fin := hcoc (-x * y) x (-y)
  have e1 : -x * y + x = -x * (y - 1) := by ring
  have e2 : x + -y = x - y := by ring
  rw [e1, e2] at hc_fin
  have ht1 : g (-x * y) x = -g x y := by
    have hmul_g : ∀ u v : 𝔽, g (u * v) u = g u v := hmul
    have e : -x * y = -(x * y) := by ring
    rw [e, hneg_x (x * y) x, hmul_g x y]
  have ht2 : g (-x * (y - 1)) (-y) = g x y := by
    have e : -x * (y - 1) = -(x * (y - 1)) := by ring
    rw [e, hneg_x (x * (y - 1)) (-y), hneg_y (x * (y - 1)) y, neg_neg,
      ← hsub_y (x * (y - 1)) y, hsym (x * (y - 1)) (y - 1), mul_comm x (y - 1),
      ← hmul' (y - 1) x, hsym (y - 1) x, hsub_y x y]
  have ht3 : g (-x * y) (x - y) = g x (-y) := by
    have e : -x * y = -(x * y) := by ring
    rw [e, hneg_x (x * y) (x - y)]
    have hq := hquad x (-y)
    have eq1 : 1 + x + -y = (x - y) + 1 := by ring
    have eq2 : x * -y = -(x * y) := by ring
    rw [eq1, eq2, hstep_x (x - y) (-(x * y)), hneg_y (x - y) (x * y), hsym (x - y) (x * y)] at hq
    exact hq.symm
  rw [ht1, ht2, ht3] at hc_fin
  have h2g : (2 : 𝔽) * g x (-y) = 0 := by linear_combination -hc_fin
  have hg_neg : g x (-y) = 0 := (mul_eq_zero.mp h2g).resolve_left h2
  rw [hneg_y x y] at hg_neg
  exact neg_eq_zero.mp hg_neg

/-- **Proposition 3 (`Cauchy_differences.tex:520-544`, repaired sign; see `README.md` Formalization
Notes Item 1)**: Let `𝔽` be a field (`2 ≠ 0`). If `f, α : 𝔽 → 𝔽` satisfy
`f (x + y) - f x - f y = α (x * y)` for all `x, y : 𝔽`, then there exist a constant `γ : 𝔽` and
additive functions `a, A : 𝔽 → 𝔽` such that `α x = a x + γ` and
`f x = (2 : 𝔽)⁻¹ * a (x ^ 2) + A x - γ` for all `x : 𝔽`. -/
theorem exists_additive_of_field_cauchyDiff_eq_apply_mul {𝔽 : Type*} [Field 𝔽]
    (h2 : (2 : 𝔽) ≠ 0) {f α : 𝔽 → 𝔽}
    (h : ∀ x y : 𝔽, f (x + y) - f x - f y = α (x * y)) :
    ∃ (γ : 𝔽) (a A : 𝔽 → 𝔽),
      (∀ x y : 𝔽, a (x + y) = a x + a y) ∧
      (∀ x y : 𝔽, A (x + y) = A x + A y) ∧
      (∀ x : 𝔽, α x = a x + γ) ∧
      ∀ x : 𝔽, f x = (2 : 𝔽)⁻¹ * a (x ^ 2) + A x - γ := by
  let a : 𝔽 → 𝔽 := fun x ↦ α x - α 0
  let g : 𝔽 → 𝔽 → 𝔽 := Function.cauchyDiff a
  have hcoc : Function.IsAddTwoCocycle g := Function.isAddTwoCocycle_cauchyDiff a
  have hsym : ∀ x y : 𝔽, g x y = g y x := Function.cauchyDiff_comm a
  have hmul : ∀ x y : 𝔽, g (x * y) x = g x y := by
    intro x y
    have hc := Function.isAddTwoCocycle_cauchyDiff f x y 1
    simp only [Function.cauchyDiff_apply, h, mul_one] at hc
    have e1 : x * (y + 1) = x * y + x := by ring
    rw [e1] at hc
    simp only [g, Function.cauchyDiff_apply, a]
    linear_combination -hc
  have ha_quad : ∀ x y z : 𝔽, a (x * y) + a (x * z + y * z) = a (x * y + x * z) + a (y * z) := by
    intro x y z
    have hc := Function.isAddTwoCocycle_cauchyDiff f x y z
    simp only [Function.cauchyDiff_apply, h] at hc
    have e1 : (x + y) * z = x * z + y * z := by ring
    have e2 : x * (y + z) = x * y + x * z := by ring
    rw [e1, e2] at hc
    simp only [a]
    linear_combination hc
  have ha_add : ∀ x y : 𝔽, a (x + y) = a x + a y := by
    intro x y
    have hg0 := eq_zero_of_isAddTwoCocycle_of_mul_left h2 (by simp [a]) ha_quad hmul x y
    simp only [Function.cauchyDiff_apply] at hg0
    linear_combination hg0
  let B : 𝔽 → 𝔽 → 𝔽 := fun x y ↦ a (x * y)
  have hbi : Function.IsBiadditive B :=
    ⟨fun x₁ x₂ y ↦ by dsimp [B]; rw [add_mul, ha_add],
     fun x y₁ y₂ ↦ by dsimp [B]; rw [mul_add, ha_add]⟩
  have hBsym : ∀ x y : 𝔽, B x y = B y x := fun x y ↦ by dsimp [B]; rw [mul_comm]
  let ftilde : 𝔽 → 𝔽 := fun x ↦ f x + α 0
  have hftilde : ∀ x y : 𝔽, Function.cauchyDiff ftilde x y = B x y := by
    intro x y
    simp only [Function.cauchyDiff_apply, ftilde, B, a]
    have hxy := h x y
    linear_combination hxy
  obtain ⟨A, hA_add, hftilde_rep⟩ :=
    exists_additive_of_cauchyDiff_eq_biadditive h2 hbi hBsym hftilde
  refine ⟨α 0, a, A, ha_add, hA_add, fun x ↦ by dsimp [a]; ring, fun x ↦ ?_⟩
  have hx := hftilde_rep x
  dsimp [ftilde, B] at hx
  rw [sq]
  linear_combination hx

/-- **Counterexample to unamended Proposition 3 (`README.md` Formalization Notes Item 1)**: On
`𝔽 = ℝ`, `f x = (1 / 2) * x ^ 2 - 1` and `α x = x + 1` solve `f (x + y) - f x - f y = α (x * y)`
for all `x, y : ℝ`, whereas no additive functions `a, A : ℝ → ℝ` and constant `γ : ℝ` satisfy
both `α x = a x + γ` and `f x = (2 : ℝ)⁻¹ * a (x ^ 2) + A x + γ` for all `x : ℝ`. -/
theorem counterexample_prop3_unamended :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 - 1
    let α : ℝ → ℝ := fun x ↦ x + 1
    (∀ x y : ℝ, f (x + y) - f x - f y = α (x * y)) ∧
      ¬ ∃ (γ : ℝ) (a A : ℝ → ℝ),
        (∀ x y : ℝ, a (x + y) = a x + a y) ∧
        (∀ x y : ℝ, A (x + y) = A x + A y) ∧
        (∀ x : ℝ, α x = a x + γ) ∧
        ∀ x : ℝ, f x = (2 : ℝ)⁻¹ * a (x ^ 2) + A x + γ := by
  intro f α
  refine ⟨fun x y ↦ by dsimp [f, α]; ring, ?_⟩
  rintro ⟨γ, a, A, ha, hA, hα, hf⟩
  have ha0 : a 0 = 0 := by
    have h0 := ha 0 0
    rw [add_zero] at h0
    linarith
  have hA0 : A 0 = 0 := by
    have h0 := hA 0 0
    rw [add_zero] at h0
    linarith
  have hα0 := hα 0
  have hf0 := hf 0
  simp [f, α, ha0, hA0] at hα0 hf0
  linarith

/-- **Remark 2 (after Proposition 3)**: Let `𝔽` be a field. If `f, α : 𝔽 → 𝔽` satisfy
`f (x + y) - f x - f y = α x * α y` for all `x, y : 𝔽`, then `α 0 = 0` or `α` is constant on `𝔽`.
-/
theorem eq_zero_or_const_of_field_cauchyDiff_eq_mul_self {𝔽 : Type*} [Field 𝔽] {f α : 𝔽 → 𝔽}
    (h : ∀ x y : 𝔽, f (x + y) - f x - f y = α x * α y) :
    α 0 = 0 ∨ ∀ x : 𝔽, α x = α 0 := by
  have hcoc : ∀ x y z : 𝔽, α x * α y + α (x + y) * α z = α x * α (y + z) + α y * α z := by
    intro x y z
    have h1 := Function.isAddTwoCocycle_cauchyDiff f x y z
    simp only [Function.cauchyDiff_apply, h] at h1
    linear_combination h1
  have h0 : ∀ x : 𝔽, α 0 * (α x - α 0) = 0 := by
    intro x
    have hc := hcoc x 0 0
    simp only [add_zero] at hc
    linear_combination hc
  by_cases hα0 : α 0 = 0
  · exact Or.inl hα0
  · exact Or.inr fun x ↦ sub_eq_zero.mp ((mul_eq_zero.mp (h0 x)).resolve_left hα0)

end FunctionalInhomogeneities

end Papers.arxiv_2603_19242
