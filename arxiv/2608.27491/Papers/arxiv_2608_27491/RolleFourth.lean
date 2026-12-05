module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Fourth-Derivative Rolle Comparison Lemma

This module formalizes the fourth-derivative Rolle comparison lemma (`\label{lem:rolle4}`)
from Stanley Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random Diameter
Disk* (`arXiv:2608.27491v1`).

Given a function `φ : ℝ → ℝ` that is continuous on `[α, β]`, four times differentiable on `(α, β)`
with `iteratedDeriv 4 φ x < 0` throughout `(α, β)`, vanishing at both endpoints `α` and `β`, and
having critical midpoint `deriv φ ((α + β) / 2) = 0`, `φ` strictly dominates the comparison parabola
`P(x) = 4 * φ ((α + β) / 2) / (β - α) ^ 2 * (x - α) * (β - x)`
on `(α, β) \ {(α + β) / 2}`. When `0 ≤ φ ((α + β) / 2)`, it follows that `0 ≤ φ t` on `[α, β]`,
and when `φ ((α + β) / 2) = 0` the midpoint is the unique interior zero of `φ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_27491

/-! ### Comparison Parabola and Quartic Auxiliary Polynomial -/

private noncomputable def rolleQuad (d α β x : ℝ) : ℝ :=
  4 * d / (β - α) ^ 2 * (x - α) * (β - x)

private noncomputable def rolleQuadDeriv1 (d α β x : ℝ) : ℝ :=
  4 * d / (β - α) ^ 2 * (α + β - 2 * x)

private noncomputable def rolleQuadDeriv2 (d α β : ℝ) : ℝ :=
  -8 * d / (β - α) ^ 2

private lemma rolleQuad_left (d α β : ℝ) : rolleQuad d α β α = 0 := by
  simp [rolleQuad]

private lemma rolleQuad_right (d α β : ℝ) : rolleQuad d α β β = 0 := by
  simp [rolleQuad]

private lemma rolleQuad_mid {α β : ℝ} (hαβ : α < β) (d : ℝ) :
    rolleQuad d α β ((α + β) / 2) = d := by
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
  unfold rolleQuad
  field_simp [hne]
  ring

private lemma rolleQuadDeriv1_mid (d α β : ℝ) :
    rolleQuadDeriv1 d α β ((α + β) / 2) = 0 := by
  unfold rolleQuadDeriv1
  ring

private lemma hasDerivAt_rolleQuad (d α β x : ℝ) :
    HasDerivAt (rolleQuad d α β) (rolleQuadDeriv1 d α β x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - α) 1 x := (hasDerivAt_id x).sub_const α
  have h2 : HasDerivAt (fun y : ℝ => β - y) (-1) x := (hasDerivAt_id x).const_sub β
  have h3 : HasDerivAt (fun y : ℝ => 4 * d / (β - α) ^ 2 * (y - α))
      (4 * d / (β - α) ^ 2 * 1) x := h1.const_mul (4 * d / (β - α) ^ 2)
  change HasDerivAt (fun y : ℝ => 4 * d / (β - α) ^ 2 * (y - α) * (β - y)) _ x
  convert h3.mul h2 using 1
  unfold rolleQuadDeriv1
  ring

private lemma hasDerivAt_rolleQuadDeriv1 (d α β x : ℝ) :
    HasDerivAt (rolleQuadDeriv1 d α β) (rolleQuadDeriv2 d α β) x := by
  have h1 : HasDerivAt (fun y : ℝ => α + β - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (α + β)
  change HasDerivAt (fun y : ℝ => 4 * d / (β - α) ^ 2 * (α + β - 2 * y)) _ x
  convert h1.const_mul (4 * d / (β - α) ^ 2) using 1
  unfold rolleQuadDeriv2
  ring

private lemma iteratedDeriv_four_rolleQuad (d α β x : ℝ) :
    iteratedDeriv 4 (rolleQuad d α β) x = 0 := by
  have h1 : deriv (rolleQuad d α β) = rolleQuadDeriv1 d α β :=
    funext fun y => (hasDerivAt_rolleQuad d α β y).deriv
  have h2 : deriv (rolleQuadDeriv1 d α β) = fun _ => rolleQuadDeriv2 d α β :=
    funext fun y => (hasDerivAt_rolleQuadDeriv1 d α β y).deriv
  have h3 : deriv (fun _ : ℝ => rolleQuadDeriv2 d α β) = fun _ => 0 :=
    funext fun _ => deriv_const _ _
  have h4 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 :=
    funext fun _ => deriv_const _ _
  simp [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3, h4]

private def rolleQuartic (α μ β x : ℝ) : ℝ :=
  (x - α) * (x - μ) ^ 2 * (x - β)

private def rolleQuarticDeriv1 (α μ β x : ℝ) : ℝ :=
  (x - μ) ^ 2 * (x - β) + (x - α) * (2 * (x - μ)) * (x - β) + (x - α) * (x - μ) ^ 2

private def rolleQuarticDeriv2 (α μ β x : ℝ) : ℝ :=
  12 * x ^ 2 - 6 * (α + 2 * μ + β) * x + 2 * (α * β + 2 * μ * (α + β) + μ ^ 2)

private def rolleQuarticDeriv3 (α μ β x : ℝ) : ℝ :=
  24 * x - 6 * (α + 2 * μ + β)

private lemma rolleQuartic_left (α μ β : ℝ) : rolleQuartic α μ β α = 0 := by
  simp [rolleQuartic]

private lemma rolleQuartic_mid (α μ β : ℝ) : rolleQuartic α μ β μ = 0 := by
  simp [rolleQuartic]

private lemma rolleQuartic_right (α μ β : ℝ) : rolleQuartic α μ β β = 0 := by
  simp [rolleQuartic]

private lemma rolleQuartic_neg_of_mem_Ioo {α μ β t : ℝ} (ht : t ∈ Set.Ioo α β) (ht_ne : t ≠ μ) :
    rolleQuartic α μ β t < 0 := by
  have h1 : 0 < t - α := sub_pos.mpr ht.1
  have h2 : 0 < (t - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)
  have h3 : t - β < 0 := sub_neg.mpr ht.2
  have h12 : 0 < (t - α) * (t - μ) ^ 2 := mul_pos h1 h2
  exact mul_neg_of_pos_of_neg h12 h3

private lemma rolleQuarticDeriv1_mid (α μ β : ℝ) :
    rolleQuarticDeriv1 α μ β μ = 0 := by
  simp [rolleQuarticDeriv1]

private lemma hasDerivAt_rolleQuartic (α μ β x : ℝ) :
    HasDerivAt (rolleQuartic α μ β) (rolleQuarticDeriv1 α μ β x) x := by
  have ha : HasDerivAt (fun y : ℝ => y - α) 1 x := (hasDerivAt_id x).sub_const α
  have hm : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
  have hm2 : HasDerivAt (fun y : ℝ => (y - μ) ^ 2) (2 * (x - μ) ^ (2 - 1) * 1) x := hm.pow 2
  have hb : HasDerivAt (fun y : ℝ => y - β) 1 x := (hasDerivAt_id x).sub_const β
  change HasDerivAt (fun y : ℝ => (y - α) * (y - μ) ^ 2 * (y - β)) _ x
  convert (ha.mul hm2).mul hb using 1
  unfold rolleQuarticDeriv1
  simp only [Pi.mul_apply]
  ring

private lemma hasDerivAt_rolleQuarticDeriv1 (α μ β x : ℝ) :
    HasDerivAt (rolleQuarticDeriv1 α μ β) (rolleQuarticDeriv2 α μ β x) x := by
  have ha : HasDerivAt (fun y : ℝ => y - α) 1 x := (hasDerivAt_id x).sub_const α
  have hm : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
  have hm2 : HasDerivAt (fun y : ℝ => (y - μ) ^ 2) (2 * (x - μ) ^ (2 - 1) * 1) x := hm.pow 2
  have h2m : HasDerivAt (fun y : ℝ => 2 * (y - μ)) (2 * 1) x := hm.const_mul (2 : ℝ)
  have hb : HasDerivAt (fun y : ℝ => y - β) 1 x := (hasDerivAt_id x).sub_const β
  change HasDerivAt (fun y : ℝ =>
    (y - μ) ^ 2 * (y - β) + (y - α) * (2 * (y - μ)) * (y - β) + (y - α) * (y - μ) ^ 2) _ x
  convert ((hm2.mul hb).add ((ha.mul h2m).mul hb)).add (ha.mul hm2) using 1
  unfold rolleQuarticDeriv2
  simp only [Pi.mul_apply]
  ring

private lemma hasDerivAt_rolleQuarticDeriv2 (α μ β x : ℝ) :
    HasDerivAt (rolleQuarticDeriv2 α μ β) (rolleQuarticDeriv3 α μ β x) x := by
  have hx : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ (2 - 1) * 1) x := hx.pow 2
  have h1 : HasDerivAt (fun y : ℝ => 12 * y ^ 2) (12 * (2 * x ^ (2 - 1) * 1)) x :=
    hx2.const_mul (12 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => 6 * (α + 2 * μ + β) * y) (6 * (α + 2 * μ + β) * 1) x :=
    hx.const_mul (6 * (α + 2 * μ + β))
  change HasDerivAt (fun y : ℝ =>
    12 * y ^ 2 - 6 * (α + 2 * μ + β) * y + 2 * (α * β + 2 * μ * (α + β) + μ ^ 2)) _ x
  convert (h1.sub h2).add_const (2 * (α * β + 2 * μ * (α + β) + μ ^ 2)) using 1
  unfold rolleQuarticDeriv3
  ring

private lemma hasDerivAt_rolleQuarticDeriv3 (α μ β x : ℝ) :
    HasDerivAt (rolleQuarticDeriv3 α μ β) 24 x := by
  have h1 : HasDerivAt (fun y : ℝ => 24 * y) (24 * 1) x := (hasDerivAt_id x).const_mul (24 : ℝ)
  change HasDerivAt (fun y : ℝ => 24 * y - 6 * (α + 2 * μ + β)) _ x
  convert h1.sub_const (6 * (α + 2 * μ + β)) using 1
  ring

private lemma iteratedDeriv_four_rolleQuartic (α μ β x : ℝ) :
    iteratedDeriv 4 (rolleQuartic α μ β) x = 24 := by
  have h1 : deriv (rolleQuartic α μ β) = rolleQuarticDeriv1 α μ β :=
    funext fun y => (hasDerivAt_rolleQuartic α μ β y).deriv
  have h2 : deriv (rolleQuarticDeriv1 α μ β) = rolleQuarticDeriv2 α μ β :=
    funext fun y => (hasDerivAt_rolleQuarticDeriv1 α μ β y).deriv
  have h3 : deriv (rolleQuarticDeriv2 α μ β) = rolleQuarticDeriv3 α μ β :=
    funext fun y => (hasDerivAt_rolleQuarticDeriv2 α μ β y).deriv
  have h4 : deriv (rolleQuarticDeriv3 α μ β) = fun _ => 24 :=
    funext fun y => (hasDerivAt_rolleQuarticDeriv3 α μ β y).deriv
  simp [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3, h4]

/-! ### Auxiliary Function and Iterated Rolle Applications -/

private noncomputable def rolleAux (φ : ℝ → ℝ) (α β lam x : ℝ) : ℝ :=
  φ x - rolleQuad (φ ((α + β) / 2)) α β x - lam * rolleQuartic α ((α + β) / 2) β x

private lemma continuousOn_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hcont : ContinuousOn φ (Set.Icc α β)) (lam : ℝ) :
    ContinuousOn (rolleAux φ α β lam) (Set.Icc α β) := by
  unfold rolleAux rolleQuad rolleQuartic
  fun_prop

private lemma deriv_rolleAux_mid {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hdiff0 : DifferentiableOn ℝ φ (Set.Ioo α β))
    (hderiv_mid : deriv φ ((α + β) / 2) = 0) (lam : ℝ) :
    deriv (rolleAux φ α β lam) ((α + β) / 2) = 0 := by
  set μ := (α + β) / 2
  have hαμ : α < μ := by dsimp [μ]; linarith
  have hμβ : μ < β := by dsimp [μ]; linarith
  have hμ_mem : μ ∈ Set.Ioo α β := ⟨hαμ, hμβ⟩
  have hφ : DifferentiableAt ℝ φ μ := hdiff0.differentiableAt (isOpen_Ioo.mem_nhds hμ_mem)
  have hd : HasDerivAt (rolleAux φ α β lam)
      (deriv φ μ - rolleQuadDeriv1 (φ μ) α β μ - lam * rolleQuarticDeriv1 α μ β μ) μ :=
    (hφ.hasDerivAt.sub (hasDerivAt_rolleQuad (φ μ) α β μ)).sub
      ((hasDerivAt_rolleQuartic α μ β μ).const_mul lam)
  rw [hd.deriv, hderiv_mid, rolleQuadDeriv1_mid, rolleQuarticDeriv1_mid]
  ring

private lemma iteratedDeriv_one_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    iteratedDeriv 1 (rolleAux φ α β lam) x =
      iteratedDeriv 1 φ x - rolleQuadDeriv1 (φ ((α + β) / 2)) α β x -
        lam * rolleQuarticDeriv1 α ((α + β) / 2) β x := by
  set d := φ ((α + β) / 2)
  set μ := (α + β) / 2
  have hφ : DifferentiableAt ℝ φ x :=
    (hdiff 0 (by omega)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hd : HasDerivAt (rolleAux φ α β lam)
      (deriv φ x - rolleQuadDeriv1 d α β x - lam * rolleQuarticDeriv1 α μ β x) x :=
    (hφ.hasDerivAt.sub (hasDerivAt_rolleQuad d α β x)).sub
      ((hasDerivAt_rolleQuartic α μ β x).const_mul lam)
  simpa [iteratedDeriv_one] using hd.deriv

private lemma iteratedDeriv_two_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    iteratedDeriv 2 (rolleAux φ α β lam) x =
      iteratedDeriv 2 φ x - rolleQuadDeriv2 (φ ((α + β) / 2)) α β -
        lam * rolleQuarticDeriv2 α ((α + β) / 2) β x := by
  set d := φ ((α + β) / 2)
  set μ := (α + β) / 2
  have hev : iteratedDeriv 1 (rolleAux φ α β lam) =ᶠ[nhds x]
      fun y => iteratedDeriv 1 φ y - rolleQuadDeriv1 d α β y -
        lam * rolleQuarticDeriv1 α μ β y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (fun _ hy => iteratedDeriv_one_rolleAux hdiff lam hy)
  have hφ : DifferentiableAt ℝ (iteratedDeriv 1 φ) x :=
    (hdiff 1 (by omega)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hd : HasDerivAt (fun y => iteratedDeriv 1 φ y - rolleQuadDeriv1 d α β y -
      lam * rolleQuarticDeriv1 α μ β y)
      (deriv (iteratedDeriv 1 φ) x - rolleQuadDeriv2 d α β -
        lam * rolleQuarticDeriv2 α μ β x) x :=
    (hφ.hasDerivAt.sub (hasDerivAt_rolleQuadDeriv1 d α β x)).sub
      ((hasDerivAt_rolleQuarticDeriv1 α μ β x).const_mul lam)
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
  simp [iteratedDeriv_succ]

private lemma iteratedDeriv_three_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    iteratedDeriv 3 (rolleAux φ α β lam) x =
      iteratedDeriv 3 φ x - lam * rolleQuarticDeriv3 α ((α + β) / 2) β x := by
  set d := φ ((α + β) / 2)
  set μ := (α + β) / 2
  have hev : iteratedDeriv 2 (rolleAux φ α β lam) =ᶠ[nhds x]
      fun y => iteratedDeriv 2 φ y - rolleQuadDeriv2 d α β -
        lam * rolleQuarticDeriv2 α μ β y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (fun _ hy => iteratedDeriv_two_rolleAux hdiff lam hy)
  have hφ : DifferentiableAt ℝ (iteratedDeriv 2 φ) x :=
    (hdiff 2 (by omega)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hd : HasDerivAt (fun y => iteratedDeriv 2 φ y - rolleQuadDeriv2 d α β -
      lam * rolleQuarticDeriv2 α μ β y)
      (deriv (iteratedDeriv 2 φ) x - lam * rolleQuarticDeriv3 α μ β x) x :=
    (hφ.hasDerivAt.sub_const _).sub ((hasDerivAt_rolleQuarticDeriv2 α μ β x).const_mul lam)
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
  simp [iteratedDeriv_succ]

private lemma differentiableOn_iteratedDeriv_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (lam : ℝ) {k : ℕ} (hk : k ≤ 3) :
    DifferentiableOn ℝ (iteratedDeriv k (rolleAux φ α β lam)) (Set.Ioo α β) := by
  set d := φ ((α + β) / 2)
  set μ := (α + β) / 2
  have hP0 : Differentiable ℝ (rolleQuad d α β) :=
    fun x => (hasDerivAt_rolleQuad d α β x).differentiableAt
  have hP1 : Differentiable ℝ (rolleQuadDeriv1 d α β) :=
    fun x => (hasDerivAt_rolleQuadDeriv1 d α β x).differentiableAt
  have hP2 : Differentiable ℝ (fun _ : ℝ => rolleQuadDeriv2 d α β) := differentiable_const _
  have hW0 : Differentiable ℝ (rolleQuartic α μ β) :=
    fun x => (hasDerivAt_rolleQuartic α μ β x).differentiableAt
  have hW1 : Differentiable ℝ (rolleQuarticDeriv1 α μ β) :=
    fun x => (hasDerivAt_rolleQuarticDeriv1 α μ β x).differentiableAt
  have hW2 : Differentiable ℝ (rolleQuarticDeriv2 α μ β) :=
    fun x => (hasDerivAt_rolleQuarticDeriv2 α μ β x).differentiableAt
  have hW3 : Differentiable ℝ (rolleQuarticDeriv3 α μ β) :=
    fun x => (hasDerivAt_rolleQuarticDeriv3 α μ β x).differentiableAt
  rcases Nat.le_succ_iff.mp hk with hk2 | rfl
  · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
    · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
      · obtain rfl : k = 0 := Nat.le_zero.mp hk0
        rw [iteratedDeriv_zero]
        exact ((hdiff 0 (by omega)).sub hP0.differentiableOn).sub
          (hW0.differentiableOn.const_mul lam)
      · refine DifferentiableOn.congr ?_ (fun _ hx => iteratedDeriv_one_rolleAux hdiff lam hx)
        exact ((hdiff 1 (by omega)).sub hP1.differentiableOn).sub
          (hW1.differentiableOn.const_mul lam)
    · refine DifferentiableOn.congr ?_ (fun _ hx => iteratedDeriv_two_rolleAux hdiff lam hx)
      exact ((hdiff 2 (by omega)).sub hP2.differentiableOn).sub
        (hW2.differentiableOn.const_mul lam)
  · refine DifferentiableOn.congr ?_ (fun _ hx => iteratedDeriv_three_rolleAux hdiff lam hx)
    exact (hdiff 3 (by omega)).sub (hW3.differentiableOn.const_mul lam)

private lemma iteratedDeriv_four_rolleAux {φ : ℝ → ℝ} {α β : ℝ}
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    iteratedDeriv 4 (rolleAux φ α β lam) x = iteratedDeriv 4 φ x - 24 * lam := by
  set μ := (α + β) / 2
  have hev3 : iteratedDeriv 3 (rolleAux φ α β lam) =ᶠ[nhds x]
      fun y => iteratedDeriv 3 φ y - lam * rolleQuarticDeriv3 α μ β y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (fun _ hy => iteratedDeriv_three_rolleAux hdiff lam hy)
  have hφ3 : DifferentiableAt ℝ (iteratedDeriv 3 φ) x :=
    (hdiff 3 (by omega)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hd3 : HasDerivAt (fun y => iteratedDeriv 3 φ y - lam * rolleQuarticDeriv3 α μ β y)
      (deriv (iteratedDeriv 3 φ) x - lam * 24) x :=
    hφ3.hasDerivAt.sub ((hasDerivAt_rolleQuarticDeriv3 α μ β x).const_mul lam)
  rw [iteratedDeriv_succ, hev3.deriv_eq, hd3.deriv]
  have h4φ : deriv (iteratedDeriv 3 φ) x = iteratedDeriv 4 φ x := by
    simp [iteratedDeriv_succ]
  rw [h4φ]
  ring

private lemma rolle_three_zeros {g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcont : ContinuousOn g (Set.Icc a d))
    (ha : g a = 0) (hb : g b = 0) (hc : g c = 0) (hd : g d = 0) :
    ∃ w₁ ∈ Set.Ioo a b, ∃ w₂ ∈ Set.Ioo b c, ∃ w₃ ∈ Set.Ioo c d,
      deriv g w₁ = 0 ∧ deriv g w₂ = 0 ∧ deriv g w₃ = 0 := by
  obtain ⟨w₁, hw₁, hgw₁⟩ := exists_deriv_eq_zero hab
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) (ha.trans hb.symm)
  obtain ⟨w₂, hw₂, hgw₂⟩ := exists_deriv_eq_zero hbc
    (hcont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) (hb.trans hc.symm)
  obtain ⟨w₃, hw₃, hgw₃⟩ := exists_deriv_eq_zero hcd
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) (hc.trans hd.symm)
  exact ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hgw₁, hgw₂, hgw₃⟩

private lemma rolle_three_step {g : ℝ → ℝ} {α β y₁ y₂ y₃ y₄ : ℝ}
    (hdiff : DifferentiableOn ℝ g (Set.Ioo α β))
    (hαy₁ : α < y₁) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃) (hy₃₄ : y₃ < y₄) (hy₄β : y₄ < β)
    (hy₁ : g y₁ = 0) (hy₂ : g y₂ = 0) (hy₃ : g y₃ = 0) (hy₄ : g y₄ = 0) :
    ∃ u₁ u₂ u₃, α < u₁ ∧ u₁ < u₂ ∧ u₂ < u₃ ∧ u₃ < β ∧
      deriv g u₁ = 0 ∧ deriv g u₂ = 0 ∧ deriv g u₃ = 0 := by
  have hcont : ContinuousOn g (Set.Icc y₁ y₄) :=
    hdiff.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hgu₁, hgu₂, hgu₃⟩ :=
    rolle_three_zeros hy₁₂ hy₂₃ hy₃₄ hcont hy₁ hy₂ hy₃ hy₄
  exact ⟨u₁, u₂, u₃, by linarith [hu₁.1], by linarith [hu₁.2, hu₂.1],
    by linarith [hu₂.2, hu₃.1], by linarith [hu₃.2], hgu₁, hgu₂, hgu₃⟩

private lemma rolle_two_step {g : ℝ → ℝ} {α β u₁ u₂ u₃ : ℝ}
    (hdiff : DifferentiableOn ℝ g (Set.Ioo α β))
    (hαu₁ : α < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) (hu₃β : u₃ < β)
    (hu₁ : g u₁ = 0) (hu₂ : g u₂ = 0) (hu₃ : g u₃ = 0) :
    ∃ v₁ v₂, α < v₁ ∧ v₁ < v₂ ∧ v₂ < β ∧ deriv g v₁ = 0 ∧ deriv g v₂ = 0 := by
  have hcont : ContinuousOn g (Set.Icc u₁ u₃) :=
    hdiff.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨v₁, hv₁, hgv₁⟩ := exists_deriv_eq_zero hu₁₂
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) (hu₁.trans hu₂.symm)
  obtain ⟨v₂, hv₂, hgv₂⟩ := exists_deriv_eq_zero hu₂₃
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) (hu₂.trans hu₃.symm)
  exact ⟨v₁, v₂, by linarith [hv₁.1], by linarith [hv₁.2, hv₂.1], by linarith [hv₂.2], hgv₁, hgv₂⟩

private lemma rolle_one_step {g : ℝ → ℝ} {α β v₁ v₂ : ℝ}
    (hdiff : DifferentiableOn ℝ g (Set.Ioo α β))
    (hαv₁ : α < v₁) (hv₁₂ : v₁ < v₂) (hv₂β : v₂ < β)
    (hv₁ : g v₁ = 0) (hv₂ : g v₂ = 0) :
    ∃ ξ ∈ Set.Ioo α β, deriv g ξ = 0 := by
  have hcont : ContinuousOn g (Set.Icc v₁ v₂) :=
    hdiff.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ξ, hξ, hgξ⟩ := exists_deriv_eq_zero hv₁₂ hcont (hv₁.trans hv₂.symm)
  exact ⟨ξ, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hgξ⟩

/-! ### Main Fourth-Derivative Rolle Theorems -/

/-- A function `ContDiffOn` of order `n` on an open set `s` has differentiable `iteratedDeriv k`
on `s` for every `k < n`. -/
theorem differentiableOn_iteratedDeriv_of_contDiffOn {n : WithTop ℕ∞} {φ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hφ : ContDiffOn ℝ n φ s) {k : ℕ}
    (hk : (k : WithTop ℕ∞) < n) :
    DifferentiableOn ℝ (iteratedDeriv k φ) s :=
  (hφ.differentiableOn_iteratedDerivWithin hk hs.uniqueDiffOn).congr
    (fun _ hx => (iteratedDerivWithin_of_isOpen hs hx).symm)

/-- If `φ` is continuous on `[α, β]`, four times differentiable on `(α, β)` with negative fourth
derivative on `(α, β)`, vanishes at both endpoints, and has critical midpoint `(α + β) / 2`,
then `φ` strictly dominates the comparison parabola
`4 * φ ((α + β) / 2) / (β - α) ^ 2 * (t - α) * (β - t)` on `(α, β) \ {(α + β) / 2}`. -/
theorem rolle_fourth_deriv_bound {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hcont : ContinuousOn φ (Set.Icc α β))
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (h4 : ∀ x ∈ Set.Ioo α β, iteratedDeriv 4 φ x < 0)
    (hα : φ α = 0) (hβ : φ β = 0)
    (hderiv_mid : deriv φ ((α + β) / 2) = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo α β) (ht_ne : t ≠ (α + β) / 2) :
    4 * φ ((α + β) / 2) / (β - α) ^ 2 * (t - α) * (β - t) < φ t := by
  set μ := (α + β) / 2
  set d := φ μ
  have hαμ : α < μ := by dsimp [μ]; linarith
  have hμβ : μ < β := by dsimp [μ]; linarith
  set lam := (φ t - rolleQuad d α β t) / rolleQuartic α μ β t
  set G := rolleAux φ α β lam
  have hWt_neg : rolleQuartic α μ β t < 0 := rolleQuartic_neg_of_mem_Ioo ht ht_ne
  have hWt_ne : rolleQuartic α μ β t ≠ 0 := hWt_neg.ne
  have hGα : G α = 0 := by
    simp [G, rolleAux, hα, rolleQuad_left, rolleQuartic_left]
  have hGμ : G μ = 0 := by
    dsimp only [G, rolleAux, μ]
    rw [rolleQuad_mid hαβ, rolleQuartic_mid]
    ring
  have hGt : G t = 0 := by
    simp only [G, rolleAux, d, μ, lam]
    rw [div_mul_cancel₀ _ hWt_ne]
    ring
  have hGβ : G β = 0 := by
    simp [G, rolleAux, hβ, rolleQuad_right, rolleQuartic_right]
  have hGcont : ContinuousOn G (Set.Icc α β) := continuousOn_rolleAux hcont lam
  have hG'_mid : iteratedDeriv 1 G μ = 0 := by
    rw [iteratedDeriv_one]
    exact deriv_rolleAux_mid hαβ (hdiff 0 (by omega)) hderiv_mid lam
  have hfour_zeros : ∃ y₁ y₂ y₃ y₄, α < y₁ ∧ y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ y₄ < β ∧
      iteratedDeriv 1 G y₁ = 0 ∧ iteratedDeriv 1 G y₂ = 0 ∧
      iteratedDeriv 1 G y₃ = 0 ∧ iteratedDeriv 1 G y₄ = 0 := by
    rcases lt_or_gt_of_ne ht_ne with htμ | hμt
    · obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hgw₁, hgw₂, hgw₃⟩ :=
        rolle_three_zeros ht.1 htμ hμβ hGcont hGα hGt hGμ hGβ
      refine ⟨w₁, w₂, μ, w₃, hw₁.1, by linarith [hw₁.2, hw₂.1], hw₂.2, hw₃.1, hw₃.2, ?_, ?_,
        hG'_mid, ?_⟩
      · simpa [iteratedDeriv_one] using hgw₁
      · simpa [iteratedDeriv_one] using hgw₂
      · simpa [iteratedDeriv_one] using hgw₃
    · obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hgw₁, hgw₂, hgw₃⟩ :=
        rolle_three_zeros hαμ hμt ht.2 hGcont hGα hGμ hGt hGβ
      refine ⟨w₁, μ, w₂, w₃, hw₁.1, hw₁.2, hw₂.1, by linarith [hw₂.2, hw₃.1], hw₃.2, ?_,
        hG'_mid, ?_, ?_⟩
      · simpa [iteratedDeriv_one] using hgw₁
      · simpa [iteratedDeriv_one] using hgw₂
      · simpa [iteratedDeriv_one] using hgw₃
  obtain ⟨y₁, y₂, y₃, y₄, hαy₁, hy₁₂, hy₂₃, hy₃₄, hy₄β, hy₁, hy₂, hy₃, hy₄⟩ := hfour_zeros
  obtain ⟨u₁, u₂, u₃, hαu₁, hu₁₂, hu₂₃, hu₃β, hu₁, hu₂, hu₃⟩ :=
    rolle_three_step (differentiableOn_iteratedDeriv_rolleAux hdiff lam (k := 1) (by omega))
      hαy₁ hy₁₂ hy₂₃ hy₃₄ hy₄β hy₁ hy₂ hy₃ hy₄
  obtain ⟨v₁, v₂, hαv₁, hv₁₂, hv₂β, hv₁, hv₂⟩ :=
    rolle_two_step (differentiableOn_iteratedDeriv_rolleAux hdiff lam (k := 2) (by omega))
      hαu₁ hu₁₂ hu₂₃ hu₃β
      (by simpa [iteratedDeriv_succ] using hu₁)
      (by simpa [iteratedDeriv_succ] using hu₂)
      (by simpa [iteratedDeriv_succ] using hu₃)
  obtain ⟨ξ, hξ, hξ4⟩ :=
    rolle_one_step (differentiableOn_iteratedDeriv_rolleAux hdiff lam (k := 3) (by omega))
      hαv₁ hv₁₂ hv₂β
      (by simpa [iteratedDeriv_succ] using hv₁)
      (by simpa [iteratedDeriv_succ] using hv₂)
  have hG4ξ : iteratedDeriv 4 G ξ = 0 := by
    simpa [iteratedDeriv_succ] using hξ4
  rw [iteratedDeriv_four_rolleAux hdiff lam hξ] at hG4ξ
  have hlam_neg : lam < 0 := by
    have h4ξ : iteratedDeriv 4 φ ξ < 0 := h4 ξ hξ
    linarith
  have hprod_pos : 0 < lam * rolleQuartic α μ β t := mul_pos_of_neg_of_neg hlam_neg hWt_neg
  have hsub : φ t - rolleQuad d α β t = lam * rolleQuartic α μ β t := by
    have : G t = 0 := hGt
    simp only [G, rolleAux] at this
    linarith
  have hlt : rolleQuad d α β t < φ t := by linarith
  simpa [rolleQuad, d, μ] using hlt

/-- Under the hypotheses of the fourth-derivative Rolle lemma with `0 ≤ φ ((α + β) / 2)`,
`0 ≤ φ t` for all `t ∈ [α, β]`. -/
theorem rolle_fourth_deriv_nonneg {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hcont : ContinuousOn φ (Set.Icc α β))
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (h4 : ∀ x ∈ Set.Ioo α β, iteratedDeriv 4 φ x < 0)
    (hα : φ α = 0) (hβ : φ β = 0)
    (hderiv_mid : deriv φ ((α + β) / 2) = 0)
    (hd : 0 ≤ φ ((α + β) / 2))
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    0 ≤ φ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hαt
  · exact hα.ge
  · rcases eq_or_lt_of_le ht.2 with rfl | htβ
    · exact hβ.ge
    · by_cases ht_mid : t = (α + β) / 2
      · rwa [ht_mid]
      · have hbound := rolle_fourth_deriv_bound hαβ hcont hdiff h4 hα hβ hderiv_mid
          ⟨hαt, htβ⟩ ht_mid
        have hparab : 0 ≤ 4 * φ ((α + β) / 2) / (β - α) ^ 2 * (t - α) * (β - t) := by
          apply mul_nonneg
          · apply mul_nonneg
            · exact div_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg _)
            · exact sub_nonneg.mpr hαt.le
          · exact sub_nonneg.mpr htβ.le
        exact hparab.trans hbound.le

/-- Under the hypotheses of the fourth-derivative Rolle lemma with `φ ((α + β) / 2) = 0`,
a point `t ∈ (α, β)` is a zero of `φ` if and only if `t = (α + β) / 2`. -/
theorem rolle_fourth_deriv_eq_zero_iff {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hcont : ContinuousOn φ (Set.Icc α β))
    (hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Set.Ioo α β))
    (h4 : ∀ x ∈ Set.Ioo α β, iteratedDeriv 4 φ x < 0)
    (hα : φ α = 0) (hβ : φ β = 0)
    (hderiv_mid : deriv φ ((α + β) / 2) = 0)
    (hmid : φ ((α + β) / 2) = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo α β) :
    φ t = 0 ↔ t = (α + β) / 2 := by
  refine ⟨fun hφt => ?_, fun htm => htm ▸ hmid⟩
  by_contra ht_ne
  have hbound := rolle_fourth_deriv_bound hαβ hcont hdiff h4 hα hβ hderiv_mid ht ht_ne
  rw [hmid, hφt] at hbound
  simp at hbound

end Papers.arxiv_2608_27491
