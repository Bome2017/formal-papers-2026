module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11179.Motzkin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Liouville Integrability of the Motzkin Model

Formalizes the mutual involution $\{I_n, I_m\} = 0$, conservation $dI_n/dt = 0$, and complete
Liouville integrability of the Motzkin polynomial hierarchy in Section 3 (`\label{sec:motzkin}`,
lines 180–183) of Fatma Aydogmus and Mustafa Mullahasanoglu,
*Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.motzkinFluxU`, `Papers.arxiv_2608_11179.motzkinFluxV`,
  `Papers.arxiv_2608_11179.motzkinFlux`: Explicit polynomial Poisson-bracket flux
  $\Phi_{n,m}(u, v)$.
- `Papers.arxiv_2608_11179.motzkin_poissonBracket_integrand_eq_dx_flux`: Pointwise exact-flux
  identity for the Poisson bracket of any two Motzkin charges.
- `Papers.arxiv_2608_11179.functionalPoissonBracket_motzkin_eq_zero`: Mutual involution
  $\{I_n, I_m\} = 0$ for all $n, m \in \mathbb{N}$ on periodic fields.
- `Papers.arxiv_2608_11179.deriv_chargeFunctional_motzkin_eq_zero`: Conservation
  $\frac{d}{dt} I_n = 0$ along the Motzkin Hamiltonian flow.
- `Papers.arxiv_2608_11179.isLiouvilleIntegrable_motzkin`: Complete Liouville integrability
  of $\{I_n\}_{n \in \mathbb{N}}$.

## Source correspondence

- Lines 180–183: `functionalPoissonBracket_motzkin_eq_zero`,
  `deriv_chargeFunctional_motzkin_eq_zero`, `isLiouvilleIntegrable_motzkin`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11179

open Finset MeasureTheory intervalIntegral

private lemma mul_pow_sub_one (k : ℕ) (x : ℝ) :
    x * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel, pow_succ']; ring

private lemma euler_bivariate_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (a b : ι → ℕ) (d : ℕ) (hdeg : ∀ j ∈ s, a j + b j = d) (u v : ℝ) :
    u * deriv (fun x ↦ ∑ j ∈ s, c j * x ^ a j * v ^ b j) u +
      v * deriv (fun y ↦ ∑ j ∈ s, c j * u ^ a j * y ^ b j) v =
      (d : ℝ) * ∑ j ∈ s, c j * u ^ a j * v ^ b j := by
  have hdu : HasDerivAt (fun x ↦ ∑ j ∈ s, c j * x ^ a j * v ^ b j)
      (∑ j ∈ s, c j * ((a j : ℝ) * u ^ (a j - 1)) * v ^ b j) u := by
    convert HasDerivAt.sum fun j _ ↦
      ((hasDerivAt_pow_sub_one (a j) u).const_mul (c j)).mul_const (v ^ b j) using 1
    ext x; simp
  have hdv : HasDerivAt (fun y ↦ ∑ j ∈ s, c j * u ^ a j * y ^ b j)
      (∑ j ∈ s, (c j * u ^ a j) * ((b j : ℝ) * v ^ (b j - 1))) v := by
    convert HasDerivAt.sum fun j _ ↦
      (hasDerivAt_pow_sub_one (b j) v).const_mul (c j * u ^ a j) using 1
    ext y; simp
  rw [hdu.deriv, hdv.deriv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd_cast : ((a j : ℝ) + (b j : ℝ)) = (d : ℝ) := by exact_mod_cast hdeg j hj
  calc
    u * (c j * ((a j : ℝ) * u ^ (a j - 1)) * v ^ b j) +
        v * (c j * u ^ a j * ((b j : ℝ) * v ^ (b j - 1)))
      = c j * (u * ((a j : ℝ) * u ^ (a j - 1))) * v ^ b j +
          c j * u ^ a j * (v * ((b j : ℝ) * v ^ (b j - 1))) := by ring
    _ = c j * ((a j : ℝ) * u ^ a j) * v ^ b j + c j * u ^ a j * ((b j : ℝ) * v ^ b j) := by
        rw [mul_pow_sub_one, mul_pow_sub_one]
    _ = ((a j : ℝ) + (b j : ℝ)) * (c j * u ^ a j * v ^ b j) := by ring
    _ = (d : ℝ) * (c j * u ^ a j * v ^ b j) := by rw [hd_cast]

private lemma euler_mul {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (d₁ d₂ : ℝ)
    (hef : ∀ u v, u * deriv (fun a ↦ f a v) u + v * deriv (fun b ↦ f u b) v = d₁ * f u v)
    (heg : ∀ u v, u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v = d₂ * g u v)
    (u v : ℝ) :
    u * deriv (fun a ↦ f a v * g a v) u + v * deriv (fun b ↦ f u b * g u b) v =
      (d₁ + d₂) * (f u v * g u v) := by
  have hfa : HasDerivAt (fun a ↦ f a v) (deriv (fun a ↦ f a v) u) u :=
    ((hf.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hga : HasDerivAt (fun a ↦ g a v) (deriv (fun a ↦ g a v) u) u :=
    ((hg.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hfb : HasDerivAt (fun b ↦ f u b) (deriv (fun b ↦ f u b) v) v :=
    ((hf.differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hgb : HasDerivAt (fun b ↦ g u b) (deriv (fun b ↦ g u b) v) v :=
    ((hg.differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hda : deriv (fun a ↦ f a v * g a v) u =
      deriv (fun a ↦ f a v) u * g u v + f u v * deriv (fun a ↦ g a v) u := (hfa.mul hga).deriv
  have hdb : deriv (fun b ↦ f u b * g u b) v =
      deriv (fun b ↦ f u b) v * g u v + f u v * deriv (fun b ↦ g u b) v := (hfb.mul hgb).deriv
  rw [hda, hdb]
  calc
    u * (deriv (fun a ↦ f a v) u * g u v + f u v * deriv (fun a ↦ g a v) u) +
        v * (deriv (fun b ↦ f u b) v * g u v + f u v * deriv (fun b ↦ g u b) v)
      = (u * deriv (fun a ↦ f a v) u + v * deriv (fun b ↦ f u b) v) * g u v +
          f u v * (u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v) := by ring
    _ = (d₁ * f u v) * g u v + f u v * (d₂ * g u v) := by rw [hef, heg]
    _ = (d₁ + d₂) * (f u v * g u v) := by ring

private lemma motzkinPartialU_euler (n : ℕ) (u v : ℝ) :
    u * deriv (fun a ↦ motzkinPartialU n a v) u + v * deriv (fun b ↦ motzkinPartialU n u b) v =
      ((n - 1 : ℕ) : ℝ) * motzkinPartialU n u v := by
  cases n with
  | zero => simp [motzkinPartialU_def]
  | succ n =>
    cases n with
    | zero => simp [motzkinPartialU_def]
    | succ n =>
      simpa [motzkinPartialU_def] using euler_bivariate_sum (Finset.Icc 1 (n + 1))
        (fun j ↦ narayanaReal (n + 1) j * ((n + 2 - j : ℕ) : ℝ))
        (fun j ↦ n + 1 - j) (fun j ↦ j) (n + 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) u v

private lemma motzkinPartialUV_euler {k : ℕ} (hk : 2 ≤ k) (u v : ℝ) :
    u * deriv (fun a ↦ motzkinPartialUV k a v) u +
      v * deriv (fun b ↦ motzkinPartialUV k u b) v =
      ((k - 2 : ℕ) : ℝ) * motzkinPartialUV k u v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 r, Nat.add_sub_cancel r 2]
  simpa [motzkinPartialUV_def] using euler_bivariate_sum (Finset.Icc 1 (r + 1))
    (fun j ↦ narayanaReal (r + 1) j * ((r + 2 - j : ℕ) : ℝ) * (j : ℝ))
    (fun j ↦ r + 1 - j) (fun j ↦ j - 1) r
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) u v

private lemma motzkinPartialVV_euler {k : ℕ} (hk : 2 ≤ k) (u v : ℝ) :
    u * deriv (fun a ↦ motzkinPartialVV k a v) u +
      v * deriv (fun b ↦ motzkinPartialVV k u b) v =
      ((k - 2 : ℕ) : ℝ) * motzkinPartialVV k u v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 r, Nat.add_sub_cancel r 2]
  have hsum_eq : ∀ a b, motzkinPartialVV (r + 2) a b =
      ∑ j ∈ Finset.Icc 2 (r + 1),
        narayanaReal (r + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
          a ^ (r + 2 - j) * b ^ (j - 2) := by
    intro a b
    simp only [motzkinPartialVV_def]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (show 1 ≤ 2 by decide)) fun j hj hnot ↦ ?_
    rw [Finset.mem_Icc] at hj hnot
    have hj1 : j = 1 := by omega
    subst hj1; simp
  simp_rw [hsum_eq]
  exact euler_bivariate_sum (Finset.Icc 2 (r + 1))
    (fun j ↦ narayanaReal (r + 1) j * (j : ℝ) * ((j - 1 : ℕ) : ℝ))
    (fun j ↦ r + 2 - j) (fun j ↦ j - 2) r
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) u v

/-- First component $A_{n,m}(u, v) = F_{uv} G_u - F_u G_{uv}$ of the Motzkin Poisson flux. -/
noncomputable def motzkinFluxU (n m : ℕ) (u v : ℝ) : ℝ :=
  motzkinPartialUV n u v * motzkinPartialU m u v -
    motzkinPartialU n u v * motzkinPartialUV m u v

/-- Second component $B_{n,m}(u, v) = F_{vv} G_u - F_u G_{vv}$ of the Motzkin Poisson flux. -/
noncomputable def motzkinFluxV (n m : ℕ) (u v : ℝ) : ℝ :=
  motzkinPartialVV n u v * motzkinPartialU m u v -
    motzkinPartialU n u v * motzkinPartialVV m u v

/-- Explicit polynomial Poisson-bracket flux $\Phi_{n,m}(u, v)$ such that
$\frac{\delta I_n}{\delta \phi}\frac{\delta I_m}{\delta \pi} -
\frac{\delta I_n}{\delta \pi}\frac{\delta I_m}{\delta \phi} = \frac{d}{dx}\Phi_{n,m}(u, v)$. -/
noncomputable def motzkinFlux (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  if n + m ≤ 2 then 0
  else -((p.1 * motzkinFluxU n m p.1 p.2 + p.2 * motzkinFluxV n m p.1 p.2) /
    ((n + m - 2 : ℕ) : ℝ))

/-- Smoothness of the polynomial flux `motzkinFlux n m`. -/
theorem contDiff_motzkinFlux (n m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (motzkinFlux n m) := by
  unfold motzkinFlux
  split_ifs
  · exact contDiff_const
  · have hA : ContDiff ℝ k (fun p : ℝ × ℝ ↦ motzkinFluxU n m p.1 p.2) :=
      ((contDiff_motzkinPartialUV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialUV m))
    have hB : ContDiff ℝ k (fun p : ℝ × ℝ ↦ motzkinFluxV n m p.1 p.2) :=
      ((contDiff_motzkinPartialVV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialVV m))
    exact (((contDiff_fst.mul hA).add (contDiff_snd.mul hB)).div_const _).neg

private lemma motzkin_hessian_comm (n m : ℕ) (u v : ℝ) :
    motzkinPartialUU n u v * motzkinPartialVV m u v =
      motzkinPartialVV n u v * motzkinPartialUU m u v := by
  by_cases hu : u = 0
  · subst hu
    have h1 := motzkin_cross_hessian n 0 v
    have h2 := motzkin_cross_hessian m 0 v
    simp only [zero_mul] at h1 h2
    by_cases hv : v = 0
    · subst hv
      have hvv_zero : ∀ k : ℕ, motzkinPartialVV k 0 0 = 0 := by
        intro k
        cases k with
        | zero => simp [motzkinPartialVV_def]
        | succ k =>
          cases k with
          | zero => simp [motzkinPartialVV_def]
          | succ k =>
            simp only [motzkinPartialVV_def]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            have hpos : 0 < k + 2 - j := by omega
            simp [zero_pow hpos.ne']
      simp [hvv_zero n, hvv_zero m]
    · have hvv_n : motzkinPartialVV n 0 v = 0 := (mul_eq_zero.mp h1.symm).resolve_left hv
      have hvv_m : motzkinPartialVV m 0 v = 0 := (mul_eq_zero.mp h2.symm).resolve_left hv
      simp [hvv_n, hvv_m]
  · apply mul_left_cancel₀ hu
    calc
      u * (motzkinPartialUU n u v * motzkinPartialVV m u v)
        = (u * motzkinPartialUU n u v) * motzkinPartialVV m u v := by ring
      _ = (v * motzkinPartialVV n u v) * motzkinPartialVV m u v := by
          rw [motzkin_cross_hessian]
      _ = motzkinPartialVV n u v * (v * motzkinPartialVV m u v) := by ring
      _ = motzkinPartialVV n u v * (u * motzkinPartialUU m u v) := by
          rw [← motzkin_cross_hessian]
      _ = u * (motzkinPartialVV n u v * motzkinPartialUU m u v) := by ring

private lemma deriv_motzkinFluxU_snd_eq_fst (n m : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinFluxU n m u b) v = deriv (fun a ↦ motzkinFluxV n m a v) u := by
  have hdUVn : HasDerivAt (fun b ↦ motzkinPartialUV n u b)
      (deriv (fun b ↦ motzkinPartialUV n u b) v) v :=
    (((contDiff_motzkinPartialUV n (m := 1)).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hdUm : HasDerivAt (fun b ↦ motzkinPartialU m u b) (motzkinPartialUV m u v) v := by
    rw [← deriv_motzkinPartialU_snd]
    exact (((contDiff_motzkinPartialU m (m := 1)).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hdUn : HasDerivAt (fun b ↦ motzkinPartialU n u b) (motzkinPartialUV n u v) v := by
    rw [← deriv_motzkinPartialU_snd]
    exact (((contDiff_motzkinPartialU n (m := 1)).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hdUVm : HasDerivAt (fun b ↦ motzkinPartialUV m u b)
      (deriv (fun b ↦ motzkinPartialUV m u b) v) v :=
    (((contDiff_motzkinPartialUV m (m := 1)).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hdA : HasDerivAt (fun b ↦ motzkinFluxU n m u b) _ v :=
    HasDerivAt.sub (hdUVn.mul hdUm) (hdUn.mul hdUVm)
  have hdVVn : HasDerivAt (fun a ↦ motzkinPartialVV n a v)
      (deriv (fun a ↦ motzkinPartialVV n a v) u) u :=
    (((contDiff_motzkinPartialVV n (m := 1)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hdUm2 : HasDerivAt (fun a ↦ motzkinPartialU m a v) (motzkinPartialUU m u v) u := by
    rw [← deriv_motzkinPartialU_fst]
    exact (((contDiff_motzkinPartialU m (m := 1)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hdUn2 : HasDerivAt (fun a ↦ motzkinPartialU n a v) (motzkinPartialUU n u v) u := by
    rw [← deriv_motzkinPartialU_fst]
    exact (((contDiff_motzkinPartialU n (m := 1)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hdVVm : HasDerivAt (fun a ↦ motzkinPartialVV m a v)
      (deriv (fun a ↦ motzkinPartialVV m a v) u) u :=
    (((contDiff_motzkinPartialVV m (m := 1)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hdB : HasDerivAt (fun a ↦ motzkinFluxV n m a v) _ u :=
    HasDerivAt.sub (hdVVn.mul hdUm2) (hdUn2.mul hdVVm)
  rw [hdA.deriv, hdB.deriv, deriv_motzkinPartialUV_snd_eq_VV_fst n,
    deriv_motzkinPartialUV_snd_eq_VV_fst m, motzkin_hessian_comm n m u v]
  ring

private lemma deriv_sub_bivariate {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (d : ℝ)
    (hef : ∀ u v, u * deriv (fun a ↦ f a v) u + v * deriv (fun b ↦ f u b) v = d * f u v)
    (heg : ∀ u v, u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v = d * g u v)
    (u v : ℝ) :
    u * deriv (fun a ↦ f a v - g a v) u + v * deriv (fun b ↦ f u b - g u b) v =
      d * (f u v - g u v) := by
  have hfa : HasDerivAt (fun a ↦ f a v) (deriv (fun a ↦ f a v) u) u :=
    ((hf.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hga : HasDerivAt (fun a ↦ g a v) (deriv (fun a ↦ g a v) u) u :=
    ((hg.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hfb : HasDerivAt (fun b ↦ f u b) (deriv (fun b ↦ f u b) v) v :=
    ((hf.differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hgb : HasDerivAt (fun b ↦ g u b) (deriv (fun b ↦ g u b) v) v :=
    ((hg.differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hda : deriv (fun a ↦ f a v - g a v) u =
      deriv (fun a ↦ f a v) u - deriv (fun a ↦ g a v) u := (hfa.sub hga).deriv
  have hdb : deriv (fun b ↦ f u b - g u b) v =
      deriv (fun b ↦ f u b) v - deriv (fun b ↦ g u b) v := (hfb.sub hgb).deriv
  rw [hda, hdb]
  calc
    u * (deriv (fun a ↦ f a v) u - deriv (fun a ↦ g a v) u) +
        v * (deriv (fun b ↦ f u b) v - deriv (fun b ↦ g u b) v)
      = (u * deriv (fun a ↦ f a v) u + v * deriv (fun b ↦ f u b) v) -
          (u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v) := by ring
    _ = d * f u v - d * g u v := by rw [hef, heg]
    _ = d * (f u v - g u v) := by ring

private lemma deriv_neg_bivariate {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (d : ℝ)
    (heg : ∀ u v, u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v = d * g u v)
    (u v : ℝ) :
    u * deriv (fun a ↦ -g a v) u + v * deriv (fun b ↦ -g u b) v = d * (-g u v) := by
  have hga : HasDerivAt (fun a ↦ g a v) (deriv (fun a ↦ g a v) u) u :=
    ((hg.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
  have hgb : HasDerivAt (fun b ↦ g u b) (deriv (fun b ↦ g u b) v) v :=
    ((hg.differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
  have hda : deriv (fun a ↦ -g a v) u = -deriv (fun a ↦ g a v) u := hga.neg.deriv
  have hdb : deriv (fun b ↦ -g u b) v = -deriv (fun b ↦ g u b) v := hgb.neg.deriv
  rw [hda, hdb]
  calc
    u * (-deriv (fun a ↦ g a v) u) + v * (-deriv (fun b ↦ g u b) v)
      = -(u * deriv (fun a ↦ g a v) u + v * deriv (fun b ↦ g u b) v) := by ring
    _ = -(d * g u v) := by rw [heg]
    _ = d * (-g u v) := by ring

private lemma motzkinFluxU_euler {n m : ℕ} (hnm : 3 ≤ n + m) (u v : ℝ) :
    u * deriv (fun a ↦ motzkinFluxU n m a v) u + v * deriv (fun b ↦ motzkinFluxU n m u b) v =
      ((n + m - 3 : ℕ) : ℝ) * motzkinFluxU n m u v := by
  by_cases hn0 : n = 0
  · subst hn0; simp [motzkinFluxU, motzkinPartialU_def, motzkinPartialUV_def]
  by_cases hm0 : m = 0
  · subst hm0; simp [motzkinFluxU, motzkinPartialU_def, motzkinPartialUV_def]
  by_cases hn1 : n = 1
  · subst hn1
    have hsimp : ∀ a b, motzkinFluxU 1 m a b = -motzkinPartialUV m a b := fun a b ↦ by
      simp [motzkinFluxU, motzkinPartialU_def, motzkinPartialUV_def]
    simp_rw [hsimp]
    have hdeg : 1 + m - 3 = m - 2 := by omega
    rw [hdeg]
    exact deriv_neg_bivariate (contDiff_motzkinPartialUV m) ((m - 2 : ℕ) : ℝ)
      (motzkinPartialUV_euler (by omega)) u v
  by_cases hm1 : m = 1
  · subst hm1
    have hsimp : ∀ a b, motzkinFluxU n 1 a b = motzkinPartialUV n a b := fun a b ↦ by
      simp [motzkinFluxU, motzkinPartialU_def, motzkinPartialUV_def]
    simp_rw [hsimp]
    have hdeg : n + 1 - 3 = n - 2 := by omega
    rw [hdeg]
    exact motzkinPartialUV_euler (by omega) u v
  have hd_eq1 : ((n - 2 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) = ((n + m - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 2 + (m - 1) = n + m - 3 by omega)
  have hd_eq2 : ((n - 1 : ℕ) : ℝ) + ((m - 2 : ℕ) : ℝ) = ((n + m - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 + (m - 2) = n + m - 3 by omega)
  exact deriv_sub_bivariate
    ((contDiff_motzkinPartialUV n).mul (contDiff_motzkinPartialU m))
    ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialUV m))
    ((n + m - 3 : ℕ) : ℝ)
    (fun a b ↦ by
      rw [← hd_eq1]
      exact euler_mul (contDiff_motzkinPartialUV n) (contDiff_motzkinPartialU m)
        ((n - 2 : ℕ) : ℝ) ((m - 1 : ℕ) : ℝ)
        (motzkinPartialUV_euler (by omega)) (motzkinPartialU_euler m) a b)
    (fun a b ↦ by
      rw [← hd_eq2]
      exact euler_mul (contDiff_motzkinPartialU n) (contDiff_motzkinPartialUV m)
        ((n - 1 : ℕ) : ℝ) ((m - 2 : ℕ) : ℝ)
        (motzkinPartialU_euler n) (motzkinPartialUV_euler (by omega)) a b) u v

private lemma motzkinFluxV_euler {n m : ℕ} (hnm : 3 ≤ n + m) (u v : ℝ) :
    u * deriv (fun a ↦ motzkinFluxV n m a v) u + v * deriv (fun b ↦ motzkinFluxV n m u b) v =
      ((n + m - 3 : ℕ) : ℝ) * motzkinFluxV n m u v := by
  by_cases hn0 : n = 0
  · subst hn0; simp [motzkinFluxV, motzkinPartialU_def, motzkinPartialVV_def]
  by_cases hm0 : m = 0
  · subst hm0; simp [motzkinFluxV, motzkinPartialU_def, motzkinPartialVV_def]
  by_cases hn1 : n = 1
  · subst hn1
    have hsimp : ∀ a b, motzkinFluxV 1 m a b = -motzkinPartialVV m a b := fun a b ↦ by
      simp [motzkinFluxV, motzkinPartialU_def, motzkinPartialVV_def]
    simp_rw [hsimp]
    have hdeg : 1 + m - 3 = m - 2 := by omega
    rw [hdeg]
    exact deriv_neg_bivariate (contDiff_motzkinPartialVV m) ((m - 2 : ℕ) : ℝ)
      (motzkinPartialVV_euler (by omega)) u v
  by_cases hm1 : m = 1
  · subst hm1
    have hsimp : ∀ a b, motzkinFluxV n 1 a b = motzkinPartialVV n a b := fun a b ↦ by
      simp [motzkinFluxV, motzkinPartialU_def, motzkinPartialVV_def]
    simp_rw [hsimp]
    have hdeg : n + 1 - 3 = n - 2 := by omega
    rw [hdeg]
    exact motzkinPartialVV_euler (by omega) u v
  have hd_eq1 : ((n - 2 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) = ((n + m - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 2 + (m - 1) = n + m - 3 by omega)
  have hd_eq2 : ((n - 1 : ℕ) : ℝ) + ((m - 2 : ℕ) : ℝ) = ((n + m - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 + (m - 2) = n + m - 3 by omega)
  exact deriv_sub_bivariate
    ((contDiff_motzkinPartialVV n).mul (contDiff_motzkinPartialU m))
    ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialVV m))
    ((n + m - 3 : ℕ) : ℝ)
    (fun a b ↦ by
      rw [← hd_eq1]
      exact euler_mul (contDiff_motzkinPartialVV n) (contDiff_motzkinPartialU m)
        ((n - 2 : ℕ) : ℝ) ((m - 1 : ℕ) : ℝ)
        (motzkinPartialVV_euler (by omega)) (motzkinPartialU_euler m) a b)
    (fun a b ↦ by
      rw [← hd_eq2]
      exact euler_mul (contDiff_motzkinPartialU n) (contDiff_motzkinPartialVV m)
        ((n - 1 : ℕ) : ℝ) ((m - 2 : ℕ) : ℝ)
        (motzkinPartialU_euler n) (motzkinPartialVV_euler (by omega)) a b) u v

private lemma deriv_motzkinFlux_fst (n m : ℕ) (u v : ℝ) :
    deriv (fun a ↦ motzkinFlux n m (a, v)) u = -motzkinFluxU n m u v := by
  unfold motzkinFlux
  split_ifs with hle
  · simp only [deriv_const']
    have hcases : (n = 0 ∨ m = 0) ∨ (n = 1 ∧ m = 1) := by omega
    rcases hcases with (rfl | rfl) | ⟨rfl, rfl⟩ <;>
      simp [motzkinFluxU, motzkinPartialU_def, motzkinPartialUV_def]
  · have hA_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ motzkinFluxU n m p.1 p.2) :=
      ((contDiff_motzkinPartialUV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialUV m))
    have hB_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ motzkinFluxV n m p.1 p.2) :=
      ((contDiff_motzkinPartialVV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialVV m))
    have hdA : HasDerivAt (fun a ↦ motzkinFluxU n m a v)
        (deriv (fun a ↦ motzkinFluxU n m a v) u) u :=
      ((hA_cd.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
    have hdB : HasDerivAt (fun a ↦ motzkinFluxV n m a v)
        (deriv (fun a ↦ motzkinFluxV n m a v) u) u :=
      ((hB_cd.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const v)) u).hasDerivAt
    have hd : HasDerivAt (fun a ↦ -((a * motzkinFluxU n m a v + v * motzkinFluxV n m a v) *
          (((n + m - 2 : ℕ) : ℝ)⁻¹))) _ u :=
      ((HasDerivAt.add ((hasDerivAt_id' u).mul hdA) (hdB.const_mul v)).mul_const
        (((n + m - 2 : ℕ) : ℝ)⁻¹)).neg
    have hdiv : (fun a ↦ -((a * motzkinFluxU n m a v + v * motzkinFluxV n m a v) /
          ((n + m - 2 : ℕ) : ℝ))) =
        fun a ↦ -((a * motzkinFluxU n m a v + v * motzkinFluxV n m a v) *
          (((n + m - 2 : ℕ) : ℝ)⁻¹)) := funext fun a ↦ by rw [div_eq_mul_inv]
    rw [hdiv, hd.deriv, ← deriv_motzkinFluxU_snd_eq_fst, one_mul, add_assoc,
      motzkinFluxU_euler (by omega)]
    have hpos : 0 < n + m - 2 := by omega
    have hden : ((n + m - 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnat : (1 : ℝ) + ((n + m - 3 : ℕ) : ℝ) = ((n + m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 + (n + m - 3) = n + m - 2 by omega)
    rw [show motzkinFluxU n m u v + ((n + m - 3 : ℕ) : ℝ) * motzkinFluxU n m u v =
        ((1 : ℝ) + ((n + m - 3 : ℕ) : ℝ)) * motzkinFluxU n m u v by ring, hnat]
    field_simp [hden]

private lemma deriv_motzkinFlux_snd (n m : ℕ) (u v : ℝ) :
    deriv (fun b ↦ motzkinFlux n m (u, b)) v = -motzkinFluxV n m u v := by
  unfold motzkinFlux
  split_ifs with hle
  · simp only [deriv_const']
    have hcases : (n = 0 ∨ m = 0) ∨ (n = 1 ∧ m = 1) := by omega
    rcases hcases with (rfl | rfl) | ⟨rfl, rfl⟩ <;>
      simp [motzkinFluxV, motzkinPartialU_def, motzkinPartialVV_def]
  · have hA_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ motzkinFluxU n m p.1 p.2) :=
      ((contDiff_motzkinPartialUV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialUV m))
    have hB_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ motzkinFluxV n m p.1 p.2) :=
      ((contDiff_motzkinPartialVV n).mul (contDiff_motzkinPartialU m)).sub
        ((contDiff_motzkinPartialU n).mul (contDiff_motzkinPartialVV m))
    have hdA : HasDerivAt (fun b ↦ motzkinFluxU n m u b)
        (deriv (fun b ↦ motzkinFluxU n m u b) v) v :=
      ((hA_cd.differentiable one_ne_zero).comp
        ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
    have hdB : HasDerivAt (fun b ↦ motzkinFluxV n m u b)
        (deriv (fun b ↦ motzkinFluxV n m u b) v) v :=
      ((hB_cd.differentiable one_ne_zero).comp
        ((differentiable_const u).prodMk differentiable_id) v).hasDerivAt
    have hd : HasDerivAt (fun b ↦ -((u * motzkinFluxU n m u b + b * motzkinFluxV n m u b) *
          (((n + m - 2 : ℕ) : ℝ)⁻¹))) _ v :=
      ((HasDerivAt.add (hdA.const_mul u) ((hasDerivAt_id' v).mul hdB)).mul_const
        (((n + m - 2 : ℕ) : ℝ)⁻¹)).neg
    have hdiv : (fun b ↦ -((u * motzkinFluxU n m u b + b * motzkinFluxV n m u b) /
          ((n + m - 2 : ℕ) : ℝ))) =
        fun b ↦ -((u * motzkinFluxU n m u b + b * motzkinFluxV n m u b) *
          (((n + m - 2 : ℕ) : ℝ)⁻¹)) := funext fun b ↦ by rw [div_eq_mul_inv]
    rw [hdiv, hd.deriv, deriv_motzkinFluxU_snd_eq_fst, one_mul]
    have hrew : u * deriv (fun a ↦ motzkinFluxV n m a v) u +
        (motzkinFluxV n m u v + v * deriv (fun b ↦ motzkinFluxV n m u b) v) =
        motzkinFluxV n m u v +
          (u * deriv (fun a ↦ motzkinFluxV n m a v) u +
            v * deriv (fun b ↦ motzkinFluxV n m u b) v) := by ring
    rw [hrew, motzkinFluxV_euler (by omega)]
    have hpos : 0 < n + m - 2 := by omega
    have hden : ((n + m - 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnat : (1 : ℝ) + ((n + m - 3 : ℕ) : ℝ) = ((n + m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 + (n + m - 3) = n + m - 2 by omega)
    rw [show motzkinFluxV n m u v + ((n + m - 3 : ℕ) : ℝ) * motzkinFluxV n m u v =
        ((1 : ℝ) + ((n + m - 3 : ℕ) : ℝ)) * motzkinFluxV n m u v by ring, hnat]
    field_simp [hden]

/-- Pointwise exact-flux identity for the Poisson bracket of any two Motzkin charges $I_n, I_m$. -/
theorem motzkin_poissonBracket_integrand_eq_dx_flux (n m : ℕ) {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ)) (x : ℝ) :
    varDerivPhi (motzkinChargeDensity n) φ π x * varDerivPi (motzkinChargeDensity m) φ π x -
      varDerivPi (motzkinChargeDensity n) φ π x * varDerivPhi (motzkinChargeDensity m) φ π x =
      dx (fun y ↦ motzkinFlux n m (π y, dx φ y)) x := by
  have hvarPhi : ∀ k : ℕ, varDerivPhi (motzkinChargeDensity k) φ π x =
      -(motzkinPartialUV k (π x) (dx φ x) * dx π x +
        motzkinPartialVV k (π x) (dx φ x) * dx (dx φ) x) := by
    intro k
    rw [varDerivPhi_def]
    have heq : (fun y ↦ deriv (fun b ↦ motzkinChargeDensity k (π y, b)) (dx φ y)) =
        fun y ↦ motzkinPartialV k (π y) (dx φ y) :=
      funext fun y ↦ deriv_motzkinChargeDensity_snd k _ _
    rw [heq, dx_comp_pair (contDiff_motzkinPartialV k) hπ hv x,
      deriv_motzkinPartialV_fst, deriv_motzkinPartialV_snd]
  have hvarPi : ∀ k : ℕ, varDerivPi (motzkinChargeDensity k) φ π x =
      motzkinPartialU k (π x) (dx φ x) := by
    intro k
    rw [varDerivPi_def, deriv_motzkinChargeDensity_fst]
  rw [hvarPhi n, hvarPhi m, hvarPi n, hvarPi m,
    dx_comp_pair (contDiff_motzkinFlux n m) hπ hv x,
    deriv_motzkinFlux_fst, deriv_motzkinFlux_snd, motzkinFluxU, motzkinFluxV]
  ring

/-- **Mutual involution** $\{I_n, I_m\} = 0$ for all Motzkin charges ($n, m \in \mathbb{N}$) on
periodic fields. -/
theorem functionalPoissonBracket_motzkin_eq_zero (n m : ℕ) {L : ℝ} {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (motzkinChargeDensity n) (motzkinChargeDensity m) φ π = 0 :=
  functionalPoissonBracket_eq_zero_of_flux (contDiff_motzkinFlux n m) hπ hv hπ_per hv_per
    (motzkin_poissonBracket_integrand_eq_dx_flux n m hπ hv)

private lemma periodic_dx2_slice {φ : ℝ → ℝ → ℝ} {L : ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L) (t : ℝ) :
    Function.Periodic (dx (fun x ↦ φ x t)) L := by
  intro x
  rw [dx_def, dx_def]
  have hshift : (fun y ↦ φ y t) = fun y ↦ φ (y + L) t := funext fun y ↦ (hφ_per t y).symm
  conv_rhs => rw [hshift]
  have hd : HasDerivAt (fun y ↦ φ (y + L) t) (deriv (fun y ↦ φ y t) (x + L)) x := by
    have hd0 : HasDerivAt (fun y ↦ φ y t) (deriv (fun y ↦ φ y t) (x + L)) (x + L) :=
      ((hφ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const) |>.differentiable
        one_ne_zero (x + L)).hasDerivAt
    exact (hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)
  exact hd.deriv.symm

private lemma contDiff_dx_slice {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (dx (fun x ↦ φ x t)) := by
  have hslice : ContDiff ℝ 2 (fun x ↦ φ x t) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have h := hslice.fderiv_right (m := 1) (by decide)
  have heq : dx (fun x ↦ φ x t) = fun y ↦ fderiv ℝ (fun x ↦ φ x t) y 1 := by
    ext y
    have hfd := (hslice.differentiable two_ne_zero y).hasFDerivAt
    rw [dx_def]
    exact (hfd.comp_hasDerivAt y (hasDerivAt_id' y)).deriv
  rw [heq]
  exact h.clm_apply contDiff_const

/-- **Conservation** $\frac{d}{dt} I_n[\phi, \pi](t) = 0$ for all $n \in \mathbb{N}$ along
Hamilton's evolution for the Motzkin Hamiltonian. -/
theorem deriv_chargeFunctional_motzkin_eq_zero (n : ℕ) {L : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution motzkinHamiltonianDensity φ π) (t₀ : ℝ) :
    deriv (fun t ↦ chargeFunctional L (motzkinChargeDensity n)
      (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ = 0 := by
  have hH_eq : motzkinHamiltonianDensity = motzkinChargeDensity 3 := by
    ext ⟨u, v⟩
    exact (motzkinPoly_three_pair u v).symm
  rw [hH_eq] at heom
  refine deriv_chargeFunctional_eq_zero_of_involution (contDiff_motzkinChargeDensity n)
    (contDiff_motzkinChargeDensity 3) hφ hπ hφ_per hπ_per heom (fun t ↦ ?_) t₀
  have hπ_t : ContDiff ℝ 1 (fun x ↦ π x t) :=
    (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  exact functionalPoissonBracket_motzkin_eq_zero n 3 hπ_t (contDiff_dx_slice hφ t)
    (hπ_per t) (periodic_dx2_slice hφ hφ_per t)

/-- **Complete Liouville integrability of the Motzkin model**: for every $n, m \in \mathbb{N}$,
the Motzkin polynomial charges $I_n = \int_0^L P_n(\pi\phi', \pi+\phi')\,dx$ are conserved
($dI_n/dt = 0$) and mutually in involution ($\{I_n, I_m\} = 0$). -/
theorem isLiouvilleIntegrable_motzkin {L : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution motzkinHamiltonianDensity φ π) :
    IsLiouvilleIntegrable L motzkinChargeDensity φ π := by
  refine ⟨fun n t ↦ deriv_chargeFunctional_motzkin_eq_zero n hφ hπ hφ_per hπ_per heom t, ?_⟩
  intro n m t
  have hπ_t : ContDiff ℝ 1 (fun x ↦ π x t) :=
    (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  exact functionalPoissonBracket_motzkin_eq_zero n m hπ_t (contDiff_dx_slice hφ t)
    (hπ_per t) (periodic_dx2_slice hφ hφ_per t)

end Papers.arxiv_2608_11179
