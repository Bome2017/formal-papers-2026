module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihide Hanaki, Yuto Sakata, Hiroki
   Yoshino, "Classification of skew left braces with additive group isomorphic to the infinite
   dihedral group", arXiv:2606.29641, https://arxiv.org/abs/2606.29641. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29641.Preliminaries

/-!
# Classification of $\gamma$-Maps on the Infinite Dihedral Group

This module formalizes the complete classification of $\gamma$-maps on the infinite dihedral group
$D_\infty$ (`DihedralGroup 0`), proved under standard Lean axioms:

1. **Coordinate functional equations**: writing $\gamma(a, s) = [p(a, s), q(a, s)]$ with
   $p : D_\infty \to \mathbb{Z}$ and $q : D_\infty \to \mathbb{Z}_2$, a map
   $\gamma : D_\infty \to \mathrm{Aut}(D_\infty)$ is a $\gamma$-map if and only if
   $$p(a, s) + (-1)^{q(a, s)} p(b, t) =
     p\bigl(a + (-1)^{s + q(a, s)} b + (-1)^s p(a, s) t,\, s + t\bigr)$$
   and
   $$q(a, s) + q(b, t) =
     q\bigl(a + (-1)^{s + q(a, s)} b + (-1)^s p(a, s) t,\, s + t\bigr)$$
   hold for all $(a, s), (b, t) \in D_\infty$.
2. **Case $q(1, 0) = 0$**: every $\gamma$-map with $q(1, 0) = 0$ belongs to one of the four
   families $\gamma_{(1)}$, $\gamma_{(2, k)}$, $\gamma_{(3)}$, or $\gamma_{(4, k)}$ ($k \in
   \mathbb{Z}$).
3. **Case $q(1, 0) = 1$**: every $\gamma$-map with $q(1, 0) = 1$ has even $p$-values and belongs
   to one of the four families $\gamma_{(5, k)}$, $\gamma_{(6, k)}$, $\gamma_{(7, k)}$, or
   $\gamma_{(8, k)}$ ($k \in \mathbb{Z}$).
4. **Full classification and parameter bijection**: the eight families exhaust all $\gamma$-maps on
   $D_\infty$ and give a canonical bijection `gammaParamEquiv : GammaFamilyParam ≃
   GammaMap (DihedralGroup 0)` characterized by evaluation at $(1, 0)$, $(0, 1)$, and $(2, 0)$.

## Main declarations

* `Papers.arxiv_2606_29641.isGammaMap_dInf_iff`, `Papers.arxiv_2606_29641.dInfAutOfPQ`,
  `Papers.arxiv_2606_29641.gammaMapOfPQ`.
* `Papers.arxiv_2606_29641.gamma1`, `Papers.arxiv_2606_29641.gamma2`,
  `Papers.arxiv_2606_29641.gamma3`, `Papers.arxiv_2606_29641.gamma4`,
  `Papers.arxiv_2606_29641.eq_gamma1_or_gamma2_of_q10_zero_q01_zero`,
  `Papers.arxiv_2606_29641.eq_gamma3_or_gamma4_of_q10_zero_q01_one`.
* `Papers.arxiv_2606_29641.even_gammaP_of_q10_eq_one`,
  `Papers.arxiv_2606_29641.gamma5`, `Papers.arxiv_2606_29641.gamma6`,
  `Papers.arxiv_2606_29641.gamma7`, `Papers.arxiv_2606_29641.gamma8`,
  `Papers.arxiv_2606_29641.eq_gamma5_or_gamma6_of_q10_one_q01_zero`,
  `Papers.arxiv_2606_29641.eq_gamma7_or_gamma8_of_q10_one_q01_one`.
* `Papers.arxiv_2606_29641.gammaMap_dInf_classification`,
  `Papers.arxiv_2606_29641.GammaFamilyParam`, `Papers.arxiv_2606_29641.gammaOfParam`,
  `Papers.arxiv_2606_29641.paramOfGamma`, `Papers.arxiv_2606_29641.gammaOfParam_surjective`,
  `Papers.arxiv_2606_29641.gammaOfParam_bijective`,
  `Papers.arxiv_2606_29641.gammaParamEquiv`.

## Source correspondence

* `hsyB20260814.tex`, Section 4, Proposition 4.1
  (, lines 246–260): `isGammaMap_dInf_iff`, `gammaP_add_sign_mul`,
  `gammaQ_add`, `gammaMapOfPQ`.
* `hsyB20260814.tex`, Section 4.1 (lines 266–396): Lemma 4.2
  (: `gammaP_zero_of_q10_eq_zero`, `gammaQ_zero_of_q10_eq_zero`,
  `gammaP_one_of_q10_eq_zero`, `gammaQ_one_of_q10_eq_zero`, `gammaPQ_of_q10_eq_zero`), Lemma 4.3
  (: `gammaP_one_zero_eq_zero_or_neg_two`, `gammaP_cases_of_q10_zero_q01_zero`,
  `gammaP_cases_of_q10_zero_q01_one`), Proposition 4.4 (: `gamma1`, `gamma2`,
  `eq_gamma1_or_gamma2_of_q10_zero_q01_zero`, `gammaPQ_of_q10_zero_q01_zero`), Proposition 4.5
  (: `gamma3`, `gamma4`, `eq_gamma3_or_gamma4_of_q10_zero_q01_one`,
  `gammaPQ_of_q10_zero_q01_one`).
* `hsyB20260814.tex`, Section 4.2 (lines 398–578) and Appendices
  A–C (lines 805–1057): Lemma 4.6 (: `gammaP_two_mul_zero_of_q10_eq_one`,
  `gammaP_two_mul_add_one_zero_of_q10_eq_one`, `gammaQ_of_q10_one_q01_zero`,
  `gammaQ_of_q10_one_q01_one`), Lemma 4.7 (: `even_gammaP_of_q10_eq_one`),
  Lemma 4.8 (: `gammaP_two_mul_one_of_q10_one_q01_zero`,
  `gammaP_two_mul_sub_one_one_of_q10_one_q01_zero`,
  `gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_zero`), Proposition 4.9 (:
  `gamma5`, `gamma6`, `eq_gamma5_or_gamma6_of_q10_one_q01_zero`, `gammaPQ_of_q10_one_q01_zero`),
  Lemma 4.10 (: `gammaP_two_mul_one_of_q10_one_q01_one`,
  `gammaP_two_mul_add_one_one_of_q10_one_q01_one`,
  `gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_one`), Proposition 4.11 (:
  `gamma7`, `gamma8`, `eq_gamma7_or_gamma8_of_q10_one_q01_one`, `gammaPQ_of_q10_one_q01_one`).
* `hsyB20260814.tex`, Section 4.3, Theorem 4.12 (lines 585–625):
  `gammaMap_dInf_classification`, `GammaFamilyParam`, `gammaOfParam`,
  `gammaOfParam_surjective`, `gammaOfParam_bijective`, `gammaParamEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29641

/-! ### 1. Integer and Modulo-$2$ Arithmetic Helpers -/

private theorem int_eq_add_mul_of_step (f : ℤ → ℤ) (d : ℤ)
    (hstep : ∀ b : ℤ, f (b + 1) = f b + d) (b : ℤ) : f b = f 0 + b * d := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n hn => rw [hstep, hn]; ring
  | pred n hn =>
    calc f (-↑n - 1) = f (-↑n - 1 + 1) - d := by rw [hstep]; ring
      _ = f (-↑n) - d := by rw [sub_add_cancel]
      _ = f 0 + (-↑n - 1) * d := by rw [hn]; ring

private theorem const_of_step {α : Type*} (f : ℤ → α) (hstep : ∀ b : ℤ, f (b + 1) = f b)
    (b : ℤ) : f b = f 0 := by
  induction b using Int.induction_on with
  | zero => rfl
  | succ n hn => exact (hstep n).trans hn
  | pred n hn =>
    exact (hstep (-↑n - 1)).symm.trans ((congrArg f (sub_add_cancel _ _)).trans hn)

private theorem zmod2_eq_intCast_of_step (f : ℤ → ZMod 2) (h0 : f 0 = 0)
    (hstep : ∀ b : ℤ, f (b + 1) = f b + 1) (b : ℤ) : f b = (b : ZMod 2) := by
  induction b using Int.induction_on with
  | zero => simpa using h0
  | succ n hn => rw [hstep, hn, Int.cast_add, Int.cast_one]
  | pred n hn =>
    have h := hstep (-↑n - 1)
    rw [sub_add_cancel, hn] at h
    calc f (-↑n - 1) = f (-↑n - 1) + 1 - 1 := (add_sub_cancel_right _ _).symm
      _ = ((-↑n : ℤ) : ZMod 2) - 1 := by rw [← h]
      _ = ((-↑n - 1 : ℤ) : ZMod 2) := by rw [Int.cast_sub, Int.cast_one]

private theorem zmod2_intCast_zmod2Sign (u : ZMod 2) : ((zmod2Sign u : ℤ) : ZMod 2) = 1 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> decide

private theorem zmod2_neg_eq_self (u : ZMod 2) : -u = u := by revert u; decide

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem intCast_zmod2_of_emod_zero {a : ℤ} (h : a % 2 = 0) : (a : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_of_emod_eq_zero h

private theorem intCast_zmod2_of_emod_one {a : ℤ} (h : a % 2 = 1) : (a : ZMod 2) = 1 := by
  have h0 : ((a - 1 : ℤ) : ZMod 2) = 0 := intCast_zmod2_of_emod_zero (by omega)
  rw [Int.cast_sub, Int.cast_one] at h0
  exact sub_eq_zero.mp h0

private theorem zmod2_intCast_step_arg (a b p : ℤ) (u s t : ZMod 2) (hp : Even p) :
    ((a + zmod2Sign u * b + zmod2Sign s * p * zmod2ToInt t : ℤ) : ZMod 2) =
      (a : ZMod 2) + (b : ZMod 2) := by
  have hp0 : (p : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp hp
  simp only [Int.cast_add, Int.cast_mul, zmod2_intCast_zmod2Sign, hp0, one_mul, mul_zero,
    zero_mul, add_zero]

private theorem exists_eq_two_mul_or_add_one (a : ℤ) :
    (∃ ℓ : ℤ, a = 2 * ℓ) ∨ (∃ ℓ : ℤ, a = 2 * ℓ + 1) := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · exact Or.inl ⟨a / 2, by omega⟩
  · exact Or.inr ⟨(a - 1) / 2, by omega⟩

private theorem exists_eq_two_mul_or_sub_one (a : ℤ) :
    (∃ ℓ : ℤ, a = 2 * ℓ) ∨ (∃ ℓ : ℤ, a = 2 * ℓ - 1) := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · exact Or.inl ⟨a / 2, by omega⟩
  · exact Or.inr ⟨(a + 1) / 2, by omega⟩

/-! ### 2. Coordinate Equations for $\gamma$-Maps on $D_\infty$ -/

/-- Evaluation of $(a, s) \cdot \gamma(a, s)(b, t)$ in $(a, s)$ coordinates on $D_\infty$. -/
theorem dInfMk_mul_apply_dInfMk (γ : DihedralGroup 0 → MulAut (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * γ (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign (s + gammaQ γ a s) * b +
        zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t) := by
  rw [apply_dInfMk_eq_dInfAut γ a s, dInfAut_apply_dInfMk, dInfMk_mul, zmod2Sign_add]
  exact congrArg (fun x ↦ dInfMk x (s + t)) (by ring)

/-- Circle multiplication in `GammaMapBrace γ` expressed in $(a, s)$ coordinates on $D_\infty$. -/
theorem gammaMapBrace_ofMul_dInfMk_mul (γ : GammaMap (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    (GammaMapBrace.ofMul (dInfMk a s) : GammaMapBrace γ) * GammaMapBrace.ofMul (dInfMk b t) =
      GammaMapBrace.ofMul (dInfMk (a + zmod2Sign (s + gammaQ γ a s) * b +
        zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t)) := by
  rw [GammaMapBrace.ofMul_mul_ofMul, dInfMk_mul_apply_dInfMk]

/-- Coordinate characterization of $\gamma$-maps on $D_\infty$: a map
$\gamma : D_\infty \to \mathrm{Aut}(D_\infty)$ with $\gamma(a, s) = [p(a, s), q(a, s)]$ is a
$\gamma$-map if and only if both coordinate equations hold for all $(a, s), (b, t) \in D_\infty$. -/
theorem isGammaMap_dInf_iff (γ : DihedralGroup 0 → MulAut (DihedralGroup 0)) :
    IsGammaMap γ ↔
      ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
        gammaP γ a s + zmod2Sign (gammaQ γ a s) * gammaP γ b t =
          gammaP γ (a + zmod2Sign (s + gammaQ γ a s) * b +
            zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t) ∧
        gammaQ γ a s + gammaQ γ b t =
          gammaQ γ (a + zmod2Sign (s + gammaQ γ a s) * b +
            zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t) := by
  rw [isGammaMap_iff, forall_dInf_iff]
  refine forall₂_congr fun a s ↦ ?_
  rw [forall_dInf_iff]
  refine forall₂_congr fun b t ↦ ?_
  rw [dInfMk_mul_apply_dInfMk, apply_dInfMk_eq_dInfAut γ _ (s + t),
    apply_dInfMk_eq_dInfAut γ a s, apply_dInfMk_eq_dInfAut γ b t, dInfAut_mul, dInfAut_inj]
  exact and_congr eq_comm eq_comm

/-- First coordinate functional equation for a bundled $\gamma$-map on $D_\infty$. -/
theorem gammaP_add_sign_mul (γ : GammaMap (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    gammaP γ a s + zmod2Sign (gammaQ γ a s) * gammaP γ b t =
      gammaP γ (a + zmod2Sign (s + gammaQ γ a s) * b +
        zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t) :=
  ((isGammaMap_dInf_iff γ).mp γ.isGammaMap a s b t).1

/-- Second coordinate functional equation for a bundled $\gamma$-map on $D_\infty$. -/
theorem gammaQ_add (γ : GammaMap (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    gammaQ γ a s + gammaQ γ b t =
      gammaQ γ (a + zmod2Sign (s + gammaQ γ a s) * b +
        zmod2Sign s * gammaP γ a s * zmod2ToInt t) (s + t) :=
  ((isGammaMap_dInf_iff γ).mp γ.isGammaMap a s b t).2

/-- Assemble a map $D_\infty \to \mathrm{Aut}(D_\infty)$ from coordinate functions
$p : \mathbb{Z} \to \mathbb{Z}_2 \to \mathbb{Z}$ and
$q : \mathbb{Z} \to \mathbb{Z}_2 \to \mathbb{Z}_2$. -/
def dInfAutOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2) :
    DihedralGroup 0 → MulAut (DihedralGroup 0) :=
  fun g ↦ dInfAut (p (dInfFst g) (dInfSnd g)) (q (dInfFst g) (dInfSnd g))

/-- Definitional equality for `dInfAutOfPQ`. -/
theorem dInfAutOfPQ_def (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2) (g : DihedralGroup 0) :
    dInfAutOfPQ p q g = dInfAut (p (dInfFst g) (dInfSnd g)) (q (dInfFst g) (dInfSnd g)) := rfl

@[simp, grind =] theorem dInfAutOfPQ_apply_dInfMk (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (a : ℤ) (s : ZMod 2) : dInfAutOfPQ p q (dInfMk a s) = dInfAut (p a s) (q a s) := by
  rw [dInfAutOfPQ_def, dInfFst_dInfMk, dInfSnd_dInfMk]

@[simp, grind =] theorem gammaP_dInfAutOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (a : ℤ) (s : ZMod 2) : gammaP (dInfAutOfPQ p q) a s = p a s := by
  rw [gammaP_def, dInfAutOfPQ_apply_dInfMk, autP_dInfAut]

@[simp, grind =] theorem gammaQ_dInfAutOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (a : ℤ) (s : ZMod 2) : gammaQ (dInfAutOfPQ p q) a s = q a s := by
  rw [gammaQ_def, dInfAutOfPQ_apply_dInfMk, autQ_dInfAut]

/-- Construct a bundled `GammaMap (DihedralGroup 0)` from coordinate functions
$p : \mathbb{Z} \to \mathbb{Z}_2 \to \mathbb{Z}$ and
$q : \mathbb{Z} \to \mathbb{Z}_2 \to \mathbb{Z}_2$ satisfying the two coordinate equations. -/
def gammaMapOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (hp : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      p a s + zmod2Sign (q a s) * p b t =
        p (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (hq : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      q a s + q b t =
        q (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t)) :
    GammaMap (DihedralGroup 0) :=
  GammaMap.ofIsGammaMap (dInfAutOfPQ p q) <| by
    rw [isGammaMap_dInf_iff]
    intro a s b t
    simp only [gammaP_dInfAutOfPQ, gammaQ_dInfAutOfPQ]
    exact ⟨hp a s b t, hq a s b t⟩

/-- Definitional equality for `gammaMapOfPQ` applied to $g \in D_\infty$. -/
theorem gammaMapOfPQ_def (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (hp : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      p a s + zmod2Sign (q a s) * p b t =
        p (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (hq : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      q a s + q b t =
        q (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (g : DihedralGroup 0) :
    gammaMapOfPQ p q hp hq g = dInfAutOfPQ p q g := rfl

@[simp, grind =] theorem gammaMapOfPQ_apply_dInfMk (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (hp : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      p a s + zmod2Sign (q a s) * p b t =
        p (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (hq : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      q a s + q b t =
        q (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (a : ℤ) (s : ZMod 2) :
    gammaMapOfPQ p q hp hq (dInfMk a s) = dInfAut (p a s) (q a s) :=
  dInfAutOfPQ_apply_dInfMk p q a s

@[simp, grind =] theorem gammaP_gammaMapOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (hp : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      p a s + zmod2Sign (q a s) * p b t =
        p (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (hq : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      q a s + q b t =
        q (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (a : ℤ) (s : ZMod 2) :
    gammaP (gammaMapOfPQ p q hp hq) a s = p a s :=
  gammaP_dInfAutOfPQ p q a s

@[simp, grind =] theorem gammaQ_gammaMapOfPQ (p : ℤ → ZMod 2 → ℤ) (q : ℤ → ZMod 2 → ZMod 2)
    (hp : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      p a s + zmod2Sign (q a s) * p b t =
        p (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (hq : ∀ (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2),
      q a s + q b t =
        q (a + zmod2Sign (s + q a s) * b + zmod2Sign s * p a s * zmod2ToInt t) (s + t))
    (a : ℤ) (s : ZMod 2) :
    gammaQ (gammaMapOfPQ p q hp hq) a s = q a s :=
  gammaQ_dInfAutOfPQ p q a s

/-! ### 3. The Case $q(1, 0) = 0$: Coordinate Reduction and $\gamma_{(1)}$–$\gamma_{(4)}$ -/

section CaseQ10Zero

variable {γ : GammaMap (DihedralGroup 0)}

/-- When $q(1, 0) = 0$, $p(b, 0) = b \, p(1, 0)$ for all $b \in \mathbb{Z}$. -/
theorem gammaP_zero_of_q10_eq_zero (hq10 : gammaQ γ 1 0 = 0) (b : ℤ) :
    gammaP γ b 0 = b * gammaP γ 1 0 := by
  have h := int_eq_add_mul_of_step (fun x ↦ gammaP γ x 0) (gammaP γ 1 0) (fun x ↦ by
    have hstep := gammaP_add_sign_mul γ 1 0 x 0
    rw [hq10] at hstep
    simpa [add_comm] using hstep.symm) b
  simpa using h

/-- When $q(1, 0) = 0$, $q(b, 0) = 0$ for all $b \in \mathbb{Z}$. -/
theorem gammaQ_zero_of_q10_eq_zero (hq10 : gammaQ γ 1 0 = 0) (b : ℤ) :
    gammaQ γ b 0 = 0 := by
  have h := const_of_step (fun x ↦ gammaQ γ x 0) (fun x ↦ by
    have hstep := gammaQ_add γ 1 0 x 0
    rw [hq10] at hstep
    simpa [add_comm] using hstep.symm) b
  simpa using h

/-- When $q(1, 0) = 0$, $p(b, 1) = p(0, 1) - b \, p(1, 0)$ for all $b \in \mathbb{Z}$. -/
theorem gammaP_one_of_q10_eq_zero (hq10 : gammaQ γ 1 0 = 0) (b : ℤ) :
    gammaP γ b 1 = gammaP γ 0 1 - b * gammaP γ 1 0 := by
  have h := gammaP_add_sign_mul γ 0 1 (-zmod2Sign (gammaQ γ 0 1) * b) 0
  rw [gammaP_zero_of_q10_eq_zero hq10] at h
  rcases zmod2_eq_zero_or_one (gammaQ γ 0 1) with hq | hq
  · rw [hq] at h; simpa [sub_eq_add_neg] using h.symm
  · rw [hq, zmod2_one_add_one] at h; simpa [sub_eq_add_neg] using h.symm

/-- When $q(1, 0) = 0$, $q(b, 1) = q(0, 1)$ for all $b \in \mathbb{Z}$. -/
theorem gammaQ_one_of_q10_eq_zero (hq10 : gammaQ γ 1 0 = 0) (b : ℤ) :
    gammaQ γ b 1 = gammaQ γ 0 1 := by
  have h := gammaQ_add γ 0 1 (-zmod2Sign (gammaQ γ 0 1) * b) 0
  rw [gammaQ_zero_of_q10_eq_zero hq10] at h
  rcases zmod2_eq_zero_or_one (gammaQ γ 0 1) with hq | hq
  · rw [hq] at h ⊢; simpa using h.symm
  · rw [hq] at h ⊢; rw [zmod2_one_add_one] at h; simpa using h.symm

/-- Combined coordinate formulas in the case $q(1, 0) = 0$. -/
theorem gammaPQ_of_q10_eq_zero (hq10 : gammaQ γ 1 0 = 0) (b : ℤ) :
    gammaP γ b 0 = b * gammaP γ 1 0 ∧ gammaQ γ b 0 = 0 ∧
      gammaP γ b 1 = gammaP γ 0 1 - b * gammaP γ 1 0 ∧ gammaQ γ b 1 = gammaQ γ 0 1 :=
  ⟨gammaP_zero_of_q10_eq_zero hq10 b, gammaQ_zero_of_q10_eq_zero hq10 b,
    gammaP_one_of_q10_eq_zero hq10 b, gammaQ_one_of_q10_eq_zero hq10 b⟩

/-- When $q(1, 0) = 0$, either $p(1, 0) = 0$ or $p(1, 0) = -2$. -/
theorem gammaP_one_zero_eq_zero_or_neg_two (hq10 : gammaQ γ 1 0 = 0) :
    gammaP γ 1 0 = 0 ∨ gammaP γ 1 0 = -2 := by
  have h := gammaP_add_sign_mul γ 1 0 0 1
  rw [hq10] at h
  simp only [zmod2Sign_zero, one_mul, add_zero, mul_zero, zmod2ToInt_one, mul_one, zero_add] at h
  rw [gammaP_one_of_q10_eq_zero hq10 (1 + gammaP γ 1 0)] at h
  have hmul : gammaP γ 1 0 * (gammaP γ 1 0 + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with h0 | h2
  · exact Or.inl h0
  · exact Or.inr (by omega)

/-- When $q(1, 0) = 0$ and $q(0, 1) = 0$, either $(p(1, 0), p(0, 1)) = (0, 0)$ or
$(p(1, 0), p(0, 1)) = (-2, k)$ for some $k \in \mathbb{Z}$. -/
theorem gammaP_cases_of_q10_zero_q01_zero (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 0) :
    (gammaP γ 1 0 = 0 ∧ gammaP γ 0 1 = 0) ∨
      (gammaP γ 1 0 = -2 ∧ ∃ k : ℤ, gammaP γ 0 1 = k) := by
  have h := gammaP_add_sign_mul γ 0 1 0 1
  rw [hq01, zmod2_one_add_one] at h
  simp only [zmod2Sign_zero, zmod2Sign_one, one_mul, mul_zero, add_zero, zmod2ToInt_one, mul_one,
    zero_add] at h
  rw [gammaP_zero_of_q10_eq_zero hq10] at h
  rcases gammaP_one_zero_eq_zero_or_neg_two hq10 with hp | hp
  · rw [hp] at h; exact Or.inl ⟨hp, by omega⟩
  · exact Or.inr ⟨hp, gammaP γ 0 1, rfl⟩

/-- Concise disjunction for the case $q(1, 0) = q(0, 1) = 0$. -/
theorem gammaP_eq_neg_two_or_zero_zero_of_q10_zero_q01_zero
    (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 0) :
    gammaP γ 1 0 = -2 ∨ (gammaP γ 1 0 = 0 ∧ gammaP γ 0 1 = 0) :=
  (gammaP_cases_of_q10_zero_q01_zero hq10 hq01).elim Or.inr (fun h ↦ Or.inl h.1)

/-- When $q(1, 0) = 0$ and $q(0, 1) = 1$, either $(p(1, 0), p(0, 1)) = (-2, 0)$ or
$(p(1, 0), p(0, 1)) = (0, k)$ for some $k \in \mathbb{Z}$. -/
theorem gammaP_cases_of_q10_zero_q01_one (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 1) :
    (gammaP γ 1 0 = -2 ∧ gammaP γ 0 1 = 0) ∨
      (gammaP γ 1 0 = 0 ∧ ∃ k : ℤ, gammaP γ 0 1 = k) := by
  have h := gammaP_add_sign_mul γ 0 1 0 1
  rw [hq01, zmod2_one_add_one] at h
  simp only [zmod2Sign_one, zmod2Sign_zero, mul_zero, add_zero, zmod2ToInt_one, mul_one,
    zero_add] at h
  rw [gammaP_zero_of_q10_eq_zero hq10] at h
  rcases gammaP_one_zero_eq_zero_or_neg_two hq10 with hp | hp
  · exact Or.inr ⟨hp, gammaP γ 0 1, rfl⟩
  · rw [hp] at h; exact Or.inl ⟨hp, by omega⟩

end CaseQ10Zero

/-- Family $\gamma_{(1)}$ on $D_\infty$, defined by $\gamma_{(1)}(a, s) = [0, 0]$. -/
def gamma1 : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (by simp) (by simp)

/-- Definitional equality for `gamma1` on $g \in D_\infty$. -/
theorem gamma1_def (g : DihedralGroup 0) : gamma1 g = dInfAut 0 0 := rfl

/-- `gamma1` coincides with `GammaMap.trivial (DihedralGroup 0)`. -/
theorem gamma1_eq_trivial : gamma1 = GammaMap.trivial (DihedralGroup 0) := by
  ext g; simp [gamma1_def]

@[simp, grind =] theorem gamma1_apply (g : DihedralGroup 0) : gamma1 g = 1 := by simp [gamma1_def]

/-- Coordinate evaluation $\gamma_{(1)}(a, s) = [0, 0]$. -/
theorem gamma1_apply_dInfMk_eq_dInfAut (a : ℤ) (s : ZMod 2) :
    gamma1 (dInfMk a s) = dInfAut 0 0 := rfl

@[simp, grind =] theorem gammaP_gamma1 (a : ℤ) (s : ZMod 2) : gammaP gamma1 a s = 0 :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaQ_gamma1 (a : ℤ) (s : ZMod 2) : gammaQ gamma1 a s = 0 :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

/-- Family $\gamma_{(2, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(2, k)}(a, s) = [s k + (-1)^{s + 1} 2 a, 0]$. -/
def gamma2 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ (fun a s ↦ zmod2ToInt s * k - zmod2Sign s * (2 * a)) (fun _ _ ↦ 0)
    (fun a s b t ↦ by
      rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [zmod2_one_add_one] <;> ring)
    (fun _ _ _ _ ↦ by simp)

/-- Definitional equality for `gamma2 k` at $(a, s) \in D_\infty$. -/
theorem gamma2_def (k a : ℤ) (s : ZMod 2) :
    gamma2 k (dInfMk a s) = dInfAut (zmod2ToInt s * k - zmod2Sign s * (2 * a)) 0 :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Evaluation of `gammaP (gamma2 k)` in terms of `zmod2Sign`. -/
@[grind =] theorem gammaP_gamma2 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma2 k) a s = zmod2ToInt s * k - zmod2Sign s * (2 * a) :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

/-- Evaluation of `gammaP (gamma2 k)` written with $(-1)^{s + 1} 2 a$. -/
theorem gammaP_gamma2' (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma2 k) a s = zmod2ToInt s * k + (-1 : ℤ) ^ (s.val + 1) * 2 * a := by
  rw [gammaP_gamma2, neg_one_pow_val_add_one]; ring

@[simp, grind =] theorem gammaQ_gamma2 (k a : ℤ) (s : ZMod 2) : gammaQ (gamma2 k) a s = 0 :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

/-- Family $\gamma_{(3)}$ on $D_\infty$, defined by $\gamma_{(3)}(a, s) = [(-1)^{s + 1} 2 a, s]$. -/
def gamma3 : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ (fun a s ↦ -zmod2Sign s * (2 * a)) (fun _ s ↦ s)
    (fun a s b t ↦ by
      rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [zmod2_one_add_one] <;> ring)
    (fun _ _ _ _ ↦ rfl)

/-- Definitional equality for `gamma3` at $(a, s) \in D_\infty$. -/
theorem gamma3_def (a : ℤ) (s : ZMod 2) :
    gamma3 (dInfMk a s) = dInfAut (-zmod2Sign s * (2 * a)) s :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Evaluation of `gammaP gamma3` in terms of `zmod2Sign`. -/
@[grind =] theorem gammaP_gamma3 (a : ℤ) (s : ZMod 2) :
    gammaP gamma3 a s = -zmod2Sign s * (2 * a) :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

/-- Evaluation of `gammaP gamma3` written with $(-1)^{s + 1} 2 a$. -/
theorem gammaP_gamma3' (a : ℤ) (s : ZMod 2) :
    gammaP gamma3 a s = (-1 : ℤ) ^ (s.val + 1) * 2 * a := by
  rw [gammaP_gamma3, neg_one_pow_val_add_one]; ring

@[simp, grind =] theorem gammaQ_gamma3 (a : ℤ) (s : ZMod 2) : gammaQ gamma3 a s = s :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

/-- Family $\gamma_{(4, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(4, k)}(a, s) = [s k, s]$. -/
def gamma4 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ (fun _ s ↦ zmod2ToInt s * k) (fun _ s ↦ s)
    (fun a s b t ↦ by
      rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [zmod2_one_add_one])
    (fun _ _ _ _ ↦ rfl)

/-- Definitional equality for `gamma4 k` at $(a, s) \in D_\infty$. -/
theorem gamma4_def (k a : ℤ) (s : ZMod 2) :
    gamma4 k (dInfMk a s) = dInfAut (zmod2ToInt s * k) s :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

@[simp, grind =] theorem gammaP_gamma4 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma4 k) a s = zmod2ToInt s * k :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaQ_gamma4 (k a : ℤ) (s : ZMod 2) : gammaQ (gamma4 k) a s = s :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

/-- Classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 0$ and $q(0, 1) = 0$. -/
theorem eq_gamma1_or_gamma2_of_q10_zero_q01_zero {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 0) :
    γ = gamma1 ∨ ∃ k : ℤ, γ = gamma2 k := by
  have hq : ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = 0 := fun a s ↦ by
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · exact gammaQ_zero_of_q10_eq_zero hq10 a
    · exact (gammaQ_one_of_q10_eq_zero hq10 a).trans hq01
  rcases gammaP_cases_of_q10_zero_q01_zero hq10 hq01 with ⟨hp10, hp01⟩ | ⟨hp10, k, hp01⟩
  · refine Or.inl (gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma1 a s).symm))
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rw [gammaP_zero_of_q10_eq_zero hq10, hp10]; simp
    · rw [gammaP_one_of_q10_eq_zero hq10, hp10, hp01]; simp
  · refine Or.inr ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma2 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rw [gammaP_zero_of_q10_eq_zero hq10, hp10, gammaP_gamma2]; simp; ring
    · rw [gammaP_one_of_q10_eq_zero hq10, hp10, hp01, gammaP_gamma2]; simp; ring

/-- Coordinate classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = q(0, 1) = 0$. -/
theorem gammaPQ_of_q10_zero_q01_zero {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 0) :
    (∀ (a : ℤ) (s : ZMod 2), gammaP γ a s = 0 ∧ gammaQ γ a s = 0) ∨
      ∃ k : ℤ, ∀ (a : ℤ) (s : ZMod 2),
        gammaP γ a s = zmod2ToInt s * k + (-1 : ℤ) ^ (s.val + 1) * 2 * a ∧ gammaQ γ a s = 0 := by
  rcases eq_gamma1_or_gamma2_of_q10_zero_q01_zero hq10 hq01 with rfl | ⟨k, rfl⟩
  · exact Or.inl fun a s ↦ ⟨gammaP_gamma1 a s, gammaQ_gamma1 a s⟩
  · exact Or.inr ⟨k, fun a s ↦ ⟨gammaP_gamma2' k a s, gammaQ_gamma2 k a s⟩⟩

/-- Classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 0$ and $q(0, 1) = 1$. -/
theorem eq_gamma3_or_gamma4_of_q10_zero_q01_one {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 1) :
    γ = gamma3 ∨ ∃ k : ℤ, γ = gamma4 k := by
  have hq : ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = s := fun a s ↦ by
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · exact gammaQ_zero_of_q10_eq_zero hq10 a
    · exact (gammaQ_one_of_q10_eq_zero hq10 a).trans hq01
  rcases gammaP_cases_of_q10_zero_q01_one hq10 hq01 with ⟨hp10, hp01⟩ | ⟨hp10, k, hp01⟩
  · refine Or.inl (gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma3 a s).symm))
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rw [gammaP_zero_of_q10_eq_zero hq10, hp10, gammaP_gamma3]; simp; ring
    · rw [gammaP_one_of_q10_eq_zero hq10, hp10, hp01, gammaP_gamma3]; simp; ring
  · refine Or.inr ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma4 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rw [gammaP_zero_of_q10_eq_zero hq10, hp10]; simp
    · rw [gammaP_one_of_q10_eq_zero hq10, hp10, hp01]; simp

/-- Coordinate classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 0$ and $q(0, 1) = 1$.
-/
theorem gammaPQ_of_q10_zero_q01_one {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 0) (hq01 : gammaQ γ 0 1 = 1) :
    (∀ (a : ℤ) (s : ZMod 2),
        gammaP γ a s = (-1 : ℤ) ^ (s.val + 1) * 2 * a ∧ gammaQ γ a s = s) ∨
      ∃ k : ℤ, ∀ (a : ℤ) (s : ZMod 2), gammaP γ a s = zmod2ToInt s * k ∧ gammaQ γ a s = s := by
  rcases eq_gamma3_or_gamma4_of_q10_zero_q01_one hq10 hq01 with rfl | ⟨k, rfl⟩
  · exact Or.inl fun a s ↦ ⟨gammaP_gamma3' a s, gammaQ_gamma3 a s⟩
  · exact Or.inr ⟨k, fun a s ↦ ⟨gammaP_gamma4 k a s, gammaQ_gamma4 k a s⟩⟩

/-! ### 4. The Case $q(1, 0) = 1$: Parity, Recurrences, and $\gamma_{(5)}$–$\gamma_{(8)}$ -/

section CaseQ10One

variable {γ : GammaMap (DihedralGroup 0)}

private theorem gammaQ_neg_one_zero_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) :
    gammaQ γ (-1) 0 = 1 := by
  have h := gammaQ_add γ (-1) 0 1 0
  rw [hq10] at h
  rcases zmod2_eq_zero_or_one (gammaQ γ (-1) 0) with hm | hm
  · rw [hm] at h; simp at h
  · exact hm

/-- When $q(1, 0) = 1$, $q(a, 0) = a \bmod 2$ in $\mathbb{Z}_2$ for all $a \in \mathbb{Z}$. -/
theorem gammaQ_zero_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) (a : ℤ) :
    gammaQ γ a 0 = (a : ZMod 2) := by
  refine zmod2_eq_intCast_of_step (fun x ↦ gammaQ γ x 0) (gammaQ_zero_zero γ) (fun x ↦ ?_) a
  have h := gammaQ_add γ x 0 (zmod2Sign (gammaQ γ x 0)) 0
  simp only [zero_add, zmod2Sign_mul_self, zmod2ToInt_zero, mul_zero, add_zero] at h
  rw [← h]
  rcases zmod2_eq_zero_or_one (gammaQ γ x 0) with hx | hx
  · rw [hx, zmod2Sign_zero, hq10]
  · rw [hx, zmod2Sign_one, gammaQ_neg_one_zero_of_q10_eq_one hq10]

private theorem gammaP_add_two_zero_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) (b : ℤ) :
    gammaP γ (b + 2) 0 = gammaP γ b 0 + gammaP γ 2 0 := by
  have hq20 : gammaQ γ 2 0 = 0 := by
    rw [gammaQ_zero_of_q10_eq_one hq10]; decide
  have h := gammaP_add_sign_mul γ 2 0 b 0
  rw [hq20] at h
  simpa [add_comm] using h.symm

/-- When $q(1, 0) = 1$, $p(2 \ell, 0) = \ell \, p(2, 0)$ for all $\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_zero_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) (ℓ : ℤ) :
    gammaP γ (2 * ℓ) 0 = ℓ * gammaP γ 2 0 := by
  have h := int_eq_add_mul_of_step (fun m ↦ gammaP γ (2 * m) 0) (gammaP γ 2 0) (fun m ↦ by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    exact gammaP_add_two_zero_of_q10_eq_one hq10 (2 * m)) ℓ
  simpa using h

/-- When $q(1, 0) = 1$, $p(2 \ell + 1, 0) = \ell \, p(2, 0) + p(1, 0)$ for all
$\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_add_one_zero_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) (ℓ : ℤ) :
    gammaP γ (2 * ℓ + 1) 0 = ℓ * gammaP γ 2 0 + gammaP γ 1 0 := by
  have h := int_eq_add_mul_of_step (fun m ↦ gammaP γ (2 * m + 1) 0) (gammaP γ 2 0) (fun m ↦ by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]
    exact gammaP_add_two_zero_of_q10_eq_one hq10 (2 * m + 1)) ℓ
  simpa [add_comm] using h

private theorem gammaQ_eq_intCast_add_mul_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1)
    (a : ℤ) (s : ZMod 2) : gammaQ γ a s = (a : ZMod 2) + gammaQ γ 0 1 * s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · simp [gammaQ_zero_of_q10_eq_one hq10]
  · have h := gammaQ_add γ 0 1 (-zmod2Sign (gammaQ γ 0 1) * a) 0
    rw [gammaQ_zero_of_q10_eq_one hq10] at h
    rcases zmod2_eq_zero_or_one (gammaQ γ 0 1) with hq | hq
    · rw [hq] at h ⊢
      simpa [zmod2_neg_eq_self] using h.symm
    · rw [hq] at h ⊢
      rw [zmod2_one_add_one] at h
      simpa [add_comm] using h.symm

/-- When $q(1, 0) = 1$ and $q(0, 1) = 0$, $q(a, s) = a \bmod 2$ for all $(a, s) \in D_\infty$. -/
theorem gammaQ_of_q10_one_q01_zero (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 0)
    (a : ℤ) (s : ZMod 2) : gammaQ γ a s = (a : ZMod 2) := by
  rw [gammaQ_eq_intCast_add_mul_of_q10_eq_one hq10, hq01, zero_mul, add_zero]

/-- When $q(1, 0) = 1$ and $q(0, 1) = 1$, $q(a, s) = (a \bmod 2) + s$ for all
$(a, s) \in D_\infty$. -/
theorem gammaQ_of_q10_one_q01_one (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 1)
    (a : ℤ) (s : ZMod 2) : gammaQ γ a s = (a : ZMod 2) + s := by
  rw [gammaQ_eq_intCast_add_mul_of_q10_eq_one hq10, hq01, one_mul]

/-- When $q(1, 0) = 1$, $p(a, s)$ is even for every $(a, s) \in D_\infty$. -/
theorem even_gammaP_of_q10_eq_one (hq10 : gammaQ γ 1 0 = 1) (a : ℤ) (s : ZMod 2) :
    Even (gammaP γ a s) := by
  have h := gammaQ_add γ a s 0 1
  simp only [mul_zero, add_zero, zmod2ToInt_one, mul_one] at h
  rw [gammaQ_eq_intCast_add_mul_of_q10_eq_one hq10 a s,
    gammaQ_eq_intCast_add_mul_of_q10_eq_one hq10 _ (s + 1)] at h
  rw [Int.cast_add, Int.cast_mul, zmod2_intCast_zmod2Sign, one_mul] at h
  have hp0 : (gammaP γ a s : ZMod 2) = 0 := by linear_combination -h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hp0
  rw [even_iff_two_dvd]
  exact hp0

/-- When $q(1, 0) = 1$ and $q(0, 1) = 0$, $p(2 \ell, 1) = p(0, 1) - \ell \, p(2, 0)$ for all
$\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_one_of_q10_one_q01_zero (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 0) (ℓ : ℤ) :
    gammaP γ (2 * ℓ) 1 = gammaP γ 0 1 - ℓ * gammaP γ 2 0 := by
  have h := gammaP_add_sign_mul γ 0 1 (2 * (-ℓ)) 0
  rw [hq01, gammaP_two_mul_zero_of_q10_eq_one hq10] at h
  simp only [zmod2Sign_zero, add_zero, zmod2Sign_one, one_mul, zmod2ToInt_zero, mul_zero,
    zero_add] at h
  rw [show (-1 : ℤ) * (2 * -ℓ) = 2 * ℓ by ring] at h
  linear_combination -h

/-- When $q(1, 0) = 1$ and $q(0, 1) = 0$,
$p(2 \ell - 1, 1) = p(0, 1) - \ell \, p(2, 0) + p(1, 0)$ for all $\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_sub_one_one_of_q10_one_q01_zero (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 0) (ℓ : ℤ) :
    gammaP γ (2 * ℓ - 1) 1 = gammaP γ 0 1 - ℓ * gammaP γ 2 0 + gammaP γ 1 0 := by
  have h := gammaP_add_sign_mul γ 0 1 (2 * (-ℓ) + 1) 0
  rw [hq01, gammaP_two_mul_add_one_zero_of_q10_eq_one hq10] at h
  simp only [zmod2Sign_zero, add_zero, zmod2Sign_one, one_mul, zmod2ToInt_zero, mul_zero,
    zero_add] at h
  rw [show (-1 : ℤ) * (2 * -ℓ + 1) = 2 * ℓ - 1 by ring] at h
  linear_combination -h

/-- When $q(1, 0) = 1$ and $q(0, 1) = 0$, either $p(2, 0) = 0$ or $p(2, 0) = -4$. -/
theorem gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_zero (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 0) : gammaP γ 2 0 = 0 ∨ gammaP γ 2 0 = -4 := by
  obtain ⟨m, hm⟩ := even_gammaP_of_q10_eq_one hq10 2 0
  have hm' : gammaP γ 2 0 = 2 * m := by omega
  have hq20 : gammaQ γ 2 0 = 0 := by rw [gammaQ_zero_of_q10_eq_one hq10]; decide
  have h := gammaP_add_sign_mul γ 2 0 0 1
  rw [hq20, hm'] at h
  simp only [zmod2Sign_zero, one_mul, add_zero, mul_zero, zmod2ToInt_one, mul_one, zero_add] at h
  rw [show (2 : ℤ) + 2 * m = 2 * (m + 1) by ring,
    gammaP_two_mul_one_of_q10_one_q01_zero hq10 hq01, hm'] at h
  have hmul : m * (m + 2) = 0 := by
    have h2 : 2 * (m * (m + 2)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  rcases mul_eq_zero.mp hmul with rfl | hm2 <;> omega

/-- When $q(1, 0) = 1$ and $q(0, 1) = 1$, $p(2 \ell, 1) = p(0, 1) - \ell \, p(2, 0)$ for all
$\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_one_of_q10_one_q01_one (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 1) (ℓ : ℤ) :
    gammaP γ (2 * ℓ) 1 = gammaP γ 0 1 - ℓ * gammaP γ 2 0 := by
  have h := gammaP_add_sign_mul γ 0 1 (2 * ℓ) 0
  rw [hq01, zmod2_one_add_one, gammaP_two_mul_zero_of_q10_eq_one hq10] at h
  simpa [sub_eq_add_neg] using h.symm

/-- When $q(1, 0) = 1$ and $q(0, 1) = 1$,
$p(2 \ell + 1, 1) = p(0, 1) - \ell \, p(2, 0) - p(1, 0)$ for all $\ell \in \mathbb{Z}$. -/
theorem gammaP_two_mul_add_one_one_of_q10_one_q01_one (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 1) (ℓ : ℤ) :
    gammaP γ (2 * ℓ + 1) 1 = gammaP γ 0 1 - ℓ * gammaP γ 2 0 - gammaP γ 1 0 := by
  have h := gammaP_add_sign_mul γ 0 1 (2 * ℓ + 1) 0
  rw [hq01, zmod2_one_add_one, gammaP_two_mul_add_one_zero_of_q10_eq_one hq10] at h
  simp only [zmod2Sign_one, zmod2Sign_zero, one_mul, zmod2ToInt_zero, mul_zero, add_zero,
    zero_add] at h
  linear_combination -h

/-- When $q(1, 0) = 1$ and $q(0, 1) = 1$, either $p(2, 0) = 0$ or $p(2, 0) = -4$. -/
theorem gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_one (hq10 : gammaQ γ 1 0 = 1)
    (hq01 : gammaQ γ 0 1 = 1) : gammaP γ 2 0 = 0 ∨ gammaP γ 2 0 = -4 := by
  obtain ⟨m, hm⟩ := even_gammaP_of_q10_eq_one hq10 2 0
  have hm' : gammaP γ 2 0 = 2 * m := by omega
  have hq20 : gammaQ γ 2 0 = 0 := by rw [gammaQ_zero_of_q10_eq_one hq10]; decide
  have h := gammaP_add_sign_mul γ 2 0 0 1
  rw [hq20, hm'] at h
  simp only [zmod2Sign_zero, one_mul, add_zero, mul_zero, zmod2ToInt_one, mul_one, zero_add] at h
  rw [show (2 : ℤ) + 2 * m = 2 * (m + 1) by ring,
    gammaP_two_mul_one_of_q10_one_q01_one hq10 hq01, hm'] at h
  have hmul : m * (m + 2) = 0 := by
    have h2 : 2 * (m * (m + 2)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  rcases mul_eq_zero.mp hmul with rfl | hm2 <;> omega

end CaseQ10One

/-- Family $\gamma_{(5, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(5, k)}(2 \ell, s) = [0, 0]$ and $\gamma_{(5, k)}(2 \ell + 1, s) = [2 k, 1]$. -/
def gamma5 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ (fun a _ ↦ if a % 2 = 0 then 0 else 2 * k) (fun a _ ↦ (a : ZMod 2))
    (fun a s b t ↦ by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [intCast_zmod2_of_emod_zero, intCast_zmod2_of_emod_one, ha, hb,
          zmod2_one_add_one] <;>
        omega)
    (fun a s b t ↦ by
      exact (zmod2_intCast_step_arg a b (if a % 2 = 0 then 0 else 2 * k) (s + (a : ZMod 2)) s t
        (by rw [even_iff_two_dvd]; split_ifs <;> omega)).symm)

/-- Definitional equality for `gamma5 k` at $(a, s) \in D_\infty$. -/
theorem gamma5_def (k a : ℤ) (s : ZMod 2) :
    gamma5 k (dInfMk a s) = dInfAut (if a % 2 = 0 then 0 else 2 * k) (a : ZMod 2) :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Closed-form evaluation of `gammaP (gamma5 k)`. -/
theorem gammaP_gamma5 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma5 k) a s = if a % 2 = 0 then 0 else 2 * k :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaQ_gamma5 (k a : ℤ) (s : ZMod 2) :
    gammaQ (gamma5 k) a s = (a : ZMod 2) :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaP_gamma5_two_mul (k ℓ : ℤ) (s : ZMod 2) :
    gammaP (gamma5 k) (2 * ℓ) s = 0 := by rw [gammaP_gamma5]; omega

@[simp, grind =] theorem gammaP_gamma5_two_mul_add_one (k ℓ : ℤ) (s : ZMod 2) :
    gammaP (gamma5 k) (2 * ℓ + 1) s = 2 * k := by rw [gammaP_gamma5]; omega

@[simp, grind =] theorem gammaP_gamma5_two_mul_sub_one (k ℓ : ℤ) (s : ZMod 2) :
    gammaP (gamma5 k) (2 * ℓ - 1) s = 2 * k := by rw [gammaP_gamma5]; omega

/-- Family $\gamma_{(6, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(6, k)}(2 \ell, 0) = [-4 \ell, 0]$, $\gamma_{(6, k)}(2 \ell + 1, 0) = [-4 \ell + 2 k, 1]$,
$\gamma_{(6, k)}(2 \ell, 1) = [4 \ell - 2 k - 2, 0]$, and
$\gamma_{(6, k)}(2 \ell - 1, 1) = [4 \ell - 2, 1]$. -/
def gamma6 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ
    (fun a s ↦
      if s = 0 then -2 * a + (if a % 2 = 0 then 0 else 2 * k + 2)
      else 2 * a - (if a % 2 = 0 then 2 * k + 2 else 0))
    (fun a _ ↦ (a : ZMod 2))
    (fun a s b t ↦ by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [intCast_zmod2_of_emod_zero, intCast_zmod2_of_emod_one, ha, hb,
          zmod2_one_add_one] <;>
        omega)
    (fun a s b t ↦ by
      exact (zmod2_intCast_step_arg a b _ (s + (a : ZMod 2)) s t
        (by rw [even_iff_two_dvd]; split_ifs <;> omega)).symm)

/-- Definitional equality for `gamma6 k` at $(a, s) \in D_\infty$. -/
theorem gamma6_def (k a : ℤ) (s : ZMod 2) :
    gamma6 k (dInfMk a s) =
      dInfAut (if s = 0 then -2 * a + (if a % 2 = 0 then 0 else 2 * k + 2)
        else 2 * a - (if a % 2 = 0 then 2 * k + 2 else 0)) (a : ZMod 2) :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Closed-form evaluation of `gammaP (gamma6 k)`. -/
theorem gammaP_gamma6 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma6 k) a s =
      if s = 0 then -2 * a + (if a % 2 = 0 then 0 else 2 * k + 2)
      else 2 * a - (if a % 2 = 0 then 2 * k + 2 else 0) :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaQ_gamma6 (k a : ℤ) (s : ZMod 2) :
    gammaQ (gamma6 k) a s = (a : ZMod 2) :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaP_gamma6_two_mul_zero (k ℓ : ℤ) :
    gammaP (gamma6 k) (2 * ℓ) 0 = -4 * ℓ := by rw [gammaP_gamma6]; simp; omega

@[simp, grind =] theorem gammaP_gamma6_two_mul_add_one_zero (k ℓ : ℤ) :
    gammaP (gamma6 k) (2 * ℓ + 1) 0 = -4 * ℓ + 2 * k := by rw [gammaP_gamma6]; simp; omega

@[simp, grind =] theorem gammaP_gamma6_two_mul_one (k ℓ : ℤ) :
    gammaP (gamma6 k) (2 * ℓ) 1 = 4 * ℓ - 2 * k - 2 := by rw [gammaP_gamma6]; simp; omega

@[simp, grind =] theorem gammaP_gamma6_two_mul_sub_one_one (k ℓ : ℤ) :
    gammaP (gamma6 k) (2 * ℓ - 1) 1 = 4 * ℓ - 2 := by rw [gammaP_gamma6]; simp; omega

@[simp, grind =] theorem gammaP_gamma6_two_mul_add_one_one (k ℓ : ℤ) :
    gammaP (gamma6 k) (2 * ℓ + 1) 1 = 4 * ℓ + 2 := by rw [gammaP_gamma6]; simp; omega

/-- Classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 1$ and $q(0, 1) = 0$. -/
theorem eq_gamma5_or_gamma6_of_q10_one_q01_zero {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 0) :
    (∃ k : ℤ, γ = gamma5 k) ∨ (∃ k : ℤ, γ = gamma6 k) := by
  obtain ⟨k, hk0⟩ := even_gammaP_of_q10_eq_one hq10 1 0
  have hk : gammaP γ 1 0 = 2 * k := by omega
  have hq : ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2) :=
    gammaQ_of_q10_one_q01_zero hq10 hq01
  rcases gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_zero hq10 hq01 with hp20 | hp20
  · obtain ⟨m, hm⟩ := even_gammaP_of_q10_eq_one hq10 0 1
    have h01_eq := gammaP_add_sign_mul γ 0 1 0 1
    rw [hq01, zmod2_one_add_one] at h01_eq
    simp only [zmod2Sign_zero, zmod2Sign_one, one_mul, mul_zero, add_zero, zmod2ToInt_one,
      mul_one, zero_add] at h01_eq
    rw [show -(1 : ℤ) * gammaP γ 0 1 = 2 * (-m) by omega,
      gammaP_two_mul_zero_of_q10_eq_one hq10, hp20] at h01_eq
    have hp01 : gammaP γ 0 1 = 0 := by omega
    refine Or.inl ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma5 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rcases exists_eq_two_mul_or_add_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
      · simp [gammaP_two_mul_zero_of_q10_eq_one hq10, hp20]
      · simp [gammaP_two_mul_add_one_zero_of_q10_eq_one hq10, hp20, hk]
    · rcases exists_eq_two_mul_or_sub_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
      · simp [gammaP_two_mul_one_of_q10_one_q01_zero hq10 hq01, hp01, hp20]
      · simp [gammaP_two_mul_sub_one_one_of_q10_one_q01_zero hq10 hq01, hp01, hp20, hk]
  · have h10_eq := gammaP_add_sign_mul γ 1 0 0 1
    rw [hq10, hk] at h10_eq
    simp only [zmod2Sign_one, zmod2Sign_zero, mul_zero, add_zero, one_mul, zmod2ToInt_one,
      mul_one, zero_add] at h10_eq
    rw [show (1 : ℤ) + 2 * k = 2 * (k + 1) - 1 by ring,
      gammaP_two_mul_sub_one_one_of_q10_one_q01_zero hq10 hq01, hp20, hk] at h10_eq
    have hp01 : gammaP γ 0 1 = -2 * k - 2 := by omega
    refine Or.inr ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma6 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rcases exists_eq_two_mul_or_add_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
      · rw [gammaP_two_mul_zero_of_q10_eq_one hq10, hp20, gammaP_gamma6_two_mul_zero]; ring
      · rw [gammaP_two_mul_add_one_zero_of_q10_eq_one hq10, hp20, hk,
          gammaP_gamma6_two_mul_add_one_zero]; ring
    · rcases exists_eq_two_mul_or_sub_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
      · rw [gammaP_two_mul_one_of_q10_one_q01_zero hq10 hq01, hp01, hp20,
          gammaP_gamma6_two_mul_one]; ring
      · rw [gammaP_two_mul_sub_one_one_of_q10_one_q01_zero hq10 hq01, hp01, hp20, hk,
          gammaP_gamma6_two_mul_sub_one_one]; ring

/-- Coordinate classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 1$ and $q(0, 1) = 0$.
-/
theorem gammaPQ_of_q10_one_q01_zero {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 0) :
    (∃ k : ℤ, (∀ (ℓ : ℤ) (s : ZMod 2), gammaP γ (2 * ℓ) s = 0 ∧ gammaP γ (2 * ℓ - 1) s = 2 * k) ∧
        ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2)) ∨
      (∃ k : ℤ, (∀ ℓ : ℤ, gammaP γ (2 * ℓ) 0 = -4 * ℓ ∧
          gammaP γ (2 * ℓ + 1) 0 = -4 * ℓ + 2 * k ∧ gammaP γ (2 * ℓ) 1 = 4 * ℓ - 2 * k - 2 ∧
          gammaP γ (2 * ℓ - 1) 1 = 4 * ℓ - 2) ∧
        ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2)) := by
  rcases eq_gamma5_or_gamma6_of_q10_one_q01_zero hq10 hq01 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨k, fun ℓ s ↦ ⟨gammaP_gamma5_two_mul k ℓ s, gammaP_gamma5_two_mul_sub_one k ℓ s⟩,
      gammaQ_gamma5 k⟩
  · exact Or.inr ⟨k, fun ℓ ↦ ⟨gammaP_gamma6_two_mul_zero k ℓ,
      gammaP_gamma6_two_mul_add_one_zero k ℓ, gammaP_gamma6_two_mul_one k ℓ,
      gammaP_gamma6_two_mul_sub_one_one k ℓ⟩, gammaQ_gamma6 k⟩

/-- Family $\gamma_{(7, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(7, k)}(2 \ell, 0) = [0, 0]$, $\gamma_{(7, k)}(2 \ell + 1, 0) = [2 k, 1]$,
$\gamma_{(7, k)}(2 \ell, 1) = [2 k, 1]$, and $\gamma_{(7, k)}(2 \ell + 1, 1) = [0, 0]$. -/
def gamma7 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ
    (fun a s ↦ if (a + zmod2ToInt s) % 2 = 0 then 0 else 2 * k)
    (fun a s ↦ (a : ZMod 2) + s)
    (fun a s b t ↦ by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [intCast_zmod2_of_emod_zero, intCast_zmod2_of_emod_one, ha, hb,
          zmod2_one_add_one] <;>
        omega)
    (fun a s b t ↦ by
      rw [zmod2_intCast_step_arg a b _ (s + ((a : ZMod 2) + s)) s t
        (by rw [even_iff_two_dvd]; split_ifs <;> omega)]
      ring)

/-- Definitional equality for `gamma7 k` at $(a, s) \in D_\infty$. -/
theorem gamma7_def (k a : ℤ) (s : ZMod 2) :
    gamma7 k (dInfMk a s) =
      dInfAut (if (a + zmod2ToInt s) % 2 = 0 then 0 else 2 * k) ((a : ZMod 2) + s) :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Closed-form evaluation of `gammaP (gamma7 k)`. -/
theorem gammaP_gamma7 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma7 k) a s = if (a + zmod2ToInt s) % 2 = 0 then 0 else 2 * k :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

/-- Evaluation of `gammaP (gamma7 k)` tested in `ZMod 2`. -/
theorem gammaP_gamma7_eq_ite_zmod2 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma7 k) a s = if (a : ZMod 2) + s = 0 then 0 else 2 * k := by
  rw [gammaP_gamma7]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    simp [intCast_zmod2_of_emod_zero, intCast_zmod2_of_emod_one, ha, zmod2_one_add_one] <;>
    omega

@[simp, grind =] theorem gammaQ_gamma7 (k a : ℤ) (s : ZMod 2) :
    gammaQ (gamma7 k) a s = (a : ZMod 2) + s :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaP_gamma7_two_mul_zero (k ℓ : ℤ) :
    gammaP (gamma7 k) (2 * ℓ) 0 = 0 := by rw [gammaP_gamma7]; simp

@[simp, grind =] theorem gammaP_gamma7_two_mul_add_one_zero (k ℓ : ℤ) :
    gammaP (gamma7 k) (2 * ℓ + 1) 0 = 2 * k := by rw [gammaP_gamma7]; simp

@[simp, grind =] theorem gammaP_gamma7_two_mul_one (k ℓ : ℤ) :
    gammaP (gamma7 k) (2 * ℓ) 1 = 2 * k := by rw [gammaP_gamma7]; simp

@[simp, grind =] theorem gammaP_gamma7_two_mul_add_one_one (k ℓ : ℤ) :
    gammaP (gamma7 k) (2 * ℓ + 1) 1 = 0 := by rw [gammaP_gamma7]; simp; omega

@[simp, grind =] theorem gammaP_gamma7_two_mul_sub_one_one (k ℓ : ℤ) :
    gammaP (gamma7 k) (2 * ℓ - 1) 1 = 0 := by rw [gammaP_gamma7]; simp

/-- Family $\gamma_{(8, k)}$ on $D_\infty$ ($k \in \mathbb{Z}$), defined by
$\gamma_{(8, k)}(2 \ell, 0) = [-4 \ell, 0]$, $\gamma_{(8, k)}(2 \ell + 1, 0) = [-4 \ell + 2 k, 1]$,
$\gamma_{(8, k)}(2 \ell, 1) = [4 \ell, 1]$, and
$\gamma_{(8, k)}(2 \ell + 1, 1) = [4 \ell - 2 k, 0]$. -/
def gamma8 (k : ℤ) : GammaMap (DihedralGroup 0) :=
  gammaMapOfPQ
    (fun a s ↦ zmod2Sign s * (-2 * a + if a % 2 = 0 then 0 else 2 * k + 2))
    (fun a s ↦ (a : ZMod 2) + s)
    (fun a s b t ↦ by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;>
        simp [intCast_zmod2_of_emod_zero, intCast_zmod2_of_emod_one, ha, hb,
          zmod2_one_add_one] <;>
        omega)
    (fun a s b t ↦ by
      rw [zmod2_intCast_step_arg a b _ (s + ((a : ZMod 2) + s)) s t
        (by
          rw [even_iff_two_dvd]
          rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
            (simp only [zmod2Sign_zero, zmod2Sign_one]; split_ifs <;> omega))]
      ring)

/-- Definitional equality for `gamma8 k` at $(a, s) \in D_\infty$. -/
theorem gamma8_def (k a : ℤ) (s : ZMod 2) :
    gamma8 k (dInfMk a s) =
      dInfAut (zmod2Sign s * (-2 * a + if a % 2 = 0 then 0 else 2 * k + 2)) ((a : ZMod 2) + s) :=
  gammaMapOfPQ_apply_dInfMk _ _ _ _ a s

/-- Closed-form evaluation of `gammaP (gamma8 k)`. -/
theorem gammaP_gamma8 (k a : ℤ) (s : ZMod 2) :
    gammaP (gamma8 k) a s = zmod2Sign s * (-2 * a + if a % 2 = 0 then 0 else 2 * k + 2) :=
  gammaP_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaQ_gamma8 (k a : ℤ) (s : ZMod 2) :
    gammaQ (gamma8 k) a s = (a : ZMod 2) + s :=
  gammaQ_gammaMapOfPQ _ _ _ _ a s

@[simp, grind =] theorem gammaP_gamma8_two_mul_zero (k ℓ : ℤ) :
    gammaP (gamma8 k) (2 * ℓ) 0 = -4 * ℓ := by rw [gammaP_gamma8]; simp; omega

@[simp, grind =] theorem gammaP_gamma8_two_mul_add_one_zero (k ℓ : ℤ) :
    gammaP (gamma8 k) (2 * ℓ + 1) 0 = -4 * ℓ + 2 * k := by rw [gammaP_gamma8]; simp; omega

@[simp, grind =] theorem gammaP_gamma8_two_mul_one (k ℓ : ℤ) :
    gammaP (gamma8 k) (2 * ℓ) 1 = 4 * ℓ := by rw [gammaP_gamma8]; simp; omega

@[simp, grind =] theorem gammaP_gamma8_two_mul_add_one_one (k ℓ : ℤ) :
    gammaP (gamma8 k) (2 * ℓ + 1) 1 = 4 * ℓ - 2 * k := by rw [gammaP_gamma8]; simp; omega

@[simp, grind =] theorem gammaP_gamma8_two_mul_sub_one_one (k ℓ : ℤ) :
    gammaP (gamma8 k) (2 * ℓ - 1) 1 = 4 * ℓ - 2 * k - 4 := by rw [gammaP_gamma8]; simp; omega

/-- Classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = 1$ and $q(0, 1) = 1$. -/
theorem eq_gamma7_or_gamma8_of_q10_one_q01_one {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 1) :
    (∃ k : ℤ, γ = gamma7 k) ∨ (∃ k : ℤ, γ = gamma8 k) := by
  obtain ⟨k, hk0⟩ := even_gammaP_of_q10_eq_one hq10 1 0
  have hk : gammaP γ 1 0 = 2 * k := by omega
  have hq : ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2) + s :=
    gammaQ_of_q10_one_q01_one hq10 hq01
  rcases gammaP_two_zero_eq_zero_or_neg_four_of_q10_one_q01_one hq10 hq01 with hp20 | hp20
  · have h10_eq := gammaP_add_sign_mul γ 1 0 0 1
    rw [hq10, hk] at h10_eq
    simp only [zmod2Sign_one, zmod2Sign_zero, mul_zero, add_zero, one_mul, zmod2ToInt_one,
      mul_one, zero_add] at h10_eq
    rw [show (1 : ℤ) + 2 * k = 2 * k + 1 by ring,
      gammaP_two_mul_add_one_one_of_q10_one_q01_one hq10 hq01, hp20, hk] at h10_eq
    have hp01 : gammaP γ 0 1 = 2 * k := by omega
    refine Or.inl ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma7 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      rcases exists_eq_two_mul_or_add_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · simp [gammaP_two_mul_zero_of_q10_eq_one hq10, hp20]
    · simp [gammaP_two_mul_add_one_zero_of_q10_eq_one hq10, hp20, hk]
    · simp [gammaP_two_mul_one_of_q10_one_q01_one hq10 hq01, hp01, hp20]
    · simp [gammaP_two_mul_add_one_one_of_q10_one_q01_one hq10 hq01, hp01, hp20, hk]
  · have h11_eq := gammaP_add_sign_mul γ 1 0 1 1
    have hp11 : gammaP γ 1 1 = gammaP γ 0 1 - 2 * k := by
      simpa [hp20, hk] using gammaP_two_mul_add_one_one_of_q10_one_q01_one hq10 hq01 0
    rw [hq10, hp11, hk] at h11_eq
    simp only [zero_add, zmod2Sign_one, zmod2Sign_zero, one_mul, zmod2ToInt_one, mul_one] at h11_eq
    rw [show (1 : ℤ) + -1 + 2 * k = 2 * k by ring,
      gammaP_two_mul_one_of_q10_one_q01_one hq10 hq01, hp20] at h11_eq
    have hp01 : gammaP γ 0 1 = 0 := by omega
    refine Or.inr ⟨k, gammaMap_ext_pq (fun a s ↦ ?_)
      (fun a s ↦ (hq a s).trans (gammaQ_gamma8 k a s).symm)⟩
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      rcases exists_eq_two_mul_or_add_one a with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · rw [gammaP_two_mul_zero_of_q10_eq_one hq10, hp20, gammaP_gamma8_two_mul_zero]; ring
    · rw [gammaP_two_mul_add_one_zero_of_q10_eq_one hq10, hp20, hk,
        gammaP_gamma8_two_mul_add_one_zero]; ring
    · rw [gammaP_two_mul_one_of_q10_one_q01_one hq10 hq01, hp01, hp20,
        gammaP_gamma8_two_mul_one]; ring
    · rw [gammaP_two_mul_add_one_one_of_q10_one_q01_one hq10 hq01, hp01, hp20, hk,
        gammaP_gamma8_two_mul_add_one_one]; ring

/-- Coordinate classification of $\gamma$-maps on $D_\infty$ with $q(1, 0) = q(0, 1) = 1$. -/
theorem gammaPQ_of_q10_one_q01_one {γ : GammaMap (DihedralGroup 0)}
    (hq10 : gammaQ γ 1 0 = 1) (hq01 : gammaQ γ 0 1 = 1) :
    (∃ k : ℤ, (∀ ℓ : ℤ, gammaP γ (2 * ℓ) 0 = 0 ∧ gammaP γ (2 * ℓ + 1) 0 = 2 * k ∧
          gammaP γ (2 * ℓ) 1 = 2 * k ∧ gammaP γ (2 * ℓ + 1) 1 = 0) ∧
        ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2) + s) ∨
      (∃ k : ℤ, (∀ ℓ : ℤ, gammaP γ (2 * ℓ) 0 = -4 * ℓ ∧
          gammaP γ (2 * ℓ + 1) 0 = -4 * ℓ + 2 * k ∧ gammaP γ (2 * ℓ) 1 = 4 * ℓ ∧
          gammaP γ (2 * ℓ + 1) 1 = 4 * ℓ - 2 * k) ∧
        ∀ (a : ℤ) (s : ZMod 2), gammaQ γ a s = (a : ZMod 2) + s) := by
  rcases eq_gamma7_or_gamma8_of_q10_one_q01_one hq10 hq01 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨k, fun ℓ ↦ ⟨gammaP_gamma7_two_mul_zero k ℓ,
      gammaP_gamma7_two_mul_add_one_zero k ℓ, gammaP_gamma7_two_mul_one k ℓ,
      gammaP_gamma7_two_mul_add_one_one k ℓ⟩, gammaQ_gamma7 k⟩
  · exact Or.inr ⟨k, fun ℓ ↦ ⟨gammaP_gamma8_two_mul_zero k ℓ,
      gammaP_gamma8_two_mul_add_one_zero k ℓ, gammaP_gamma8_two_mul_one k ℓ,
      gammaP_gamma8_two_mul_add_one_one k ℓ⟩, gammaQ_gamma8 k⟩

/-! ### 5. Generator Evaluations, Circle Products, and Complete Classification -/

@[simp, grind =] theorem gammaP_gamma2_one_zero (k : ℤ) : gammaP (gamma2 k) 1 0 = -2 := by
  rw [gammaP_gamma2]; simp
@[simp, grind =] theorem gammaP_gamma2_neg_one_zero (k : ℤ) : gammaP (gamma2 k) (-1) 0 = 2 := by
  rw [gammaP_gamma2]; simp
@[simp, grind =] theorem gammaP_gamma2_zero_one (k : ℤ) : gammaP (gamma2 k) 0 1 = k := by
  rw [gammaP_gamma2]; simp
@[simp, grind =] theorem gammaP_gamma2_two_zero (k : ℤ) : gammaP (gamma2 k) 2 0 = -4 := by
  rw [gammaP_gamma2]; simp
@[simp, grind =] theorem gammaP_gamma2_neg_two_zero (k : ℤ) : gammaP (gamma2 k) (-2) 0 = 4 := by
  rw [gammaP_gamma2]; simp
@[simp, grind =] theorem gamma2_apply_one_zero (k : ℤ) :
    gamma2 k (dInfMk 1 0) = dInfAut (-2) 0 := by rw [gamma2_def]; simp
@[simp, grind =] theorem gamma2_apply_zero_one (k : ℤ) :
    gamma2 k (dInfMk 0 1) = dInfAut k 0 := by rw [gamma2_def]; simp
@[simp, grind =] theorem gamma2_apply_two_zero (k : ℤ) :
    gamma2 k (dInfMk 2 0) = dInfAut (-4) 0 := by rw [gamma2_def]; simp

@[simp, grind =] theorem gammaP_gamma3_one_zero : gammaP gamma3 1 0 = -2 := by
  rw [gammaP_gamma3]; simp
@[simp, grind =] theorem gammaP_gamma3_neg_one_zero : gammaP gamma3 (-1) 0 = 2 := by
  rw [gammaP_gamma3]; simp
@[simp, grind =] theorem gammaP_gamma3_zero_one : gammaP gamma3 0 1 = 0 := by
  rw [gammaP_gamma3]; simp
@[simp, grind =] theorem gammaP_gamma3_two_zero : gammaP gamma3 2 0 = -4 := by
  rw [gammaP_gamma3]; simp
@[simp, grind =] theorem gammaP_gamma3_neg_two_zero : gammaP gamma3 (-2) 0 = 4 := by
  rw [gammaP_gamma3]; simp
@[simp, grind =] theorem gamma3_apply_one_zero : gamma3 (dInfMk 1 0) = dInfAut (-2) 0 := by
  rw [gamma3_def]; simp
@[simp, grind =] theorem gamma3_apply_zero_one : gamma3 (dInfMk 0 1) = dInfAut 0 1 := by
  rw [gamma3_def]; simp
@[simp, grind =] theorem gamma3_apply_two_zero : gamma3 (dInfMk 2 0) = dInfAut (-4) 0 := by
  rw [gamma3_def]; simp

@[simp, grind =] theorem gamma4_apply_one_zero (k : ℤ) : gamma4 k (dInfMk 1 0) = 1 := by
  rw [gamma4_def]; simp
@[simp, grind =] theorem gamma4_apply_zero_one (k : ℤ) : gamma4 k (dInfMk 0 1) = dInfAut k 1 := by
  rw [gamma4_def]; simp
@[simp, grind =] theorem gamma4_apply_two_zero (k : ℤ) : gamma4 k (dInfMk 2 0) = 1 := by
  rw [gamma4_def]; simp

private theorem zmod2_ofNat_two : (2 : ZMod 2) = 0 := by decide

@[simp, grind =] theorem gammaP_gamma5_one_zero (k : ℤ) : gammaP (gamma5 k) 1 0 = 2 * k := by
  rw [gammaP_gamma5]; simp
@[simp, grind =] theorem gammaP_gamma5_neg_one_zero (k : ℤ) :
    gammaP (gamma5 k) (-1) 0 = 2 * k := by rw [gammaP_gamma5]; omega
@[simp, grind =] theorem gammaP_gamma5_zero_one (k : ℤ) : gammaP (gamma5 k) 0 1 = 0 := by
  rw [gammaP_gamma5]; simp
@[simp, grind =] theorem gammaP_gamma5_two_zero (k : ℤ) : gammaP (gamma5 k) 2 0 = 0 := by
  rw [gammaP_gamma5]; simp
@[simp, grind =] theorem gammaP_gamma5_neg_two_zero (k : ℤ) : gammaP (gamma5 k) (-2) 0 = 0 := by
  rw [gammaP_gamma5]; omega
@[simp, grind =] theorem gamma5_apply_one_zero (k : ℤ) :
    gamma5 k (dInfMk 1 0) = dInfAut (2 * k) 1 := by rw [gamma5_def]; simp
@[simp, grind =] theorem gamma5_apply_zero_one (k : ℤ) : gamma5 k (dInfMk 0 1) = 1 := by
  rw [gamma5_def]; simp
@[simp, grind =] theorem gamma5_apply_two_zero (k : ℤ) : gamma5 k (dInfMk 2 0) = 1 := by
  rw [gamma5_def]; simp [zmod2_ofNat_two]

@[simp, grind =] theorem gammaP_gamma6_one_zero (k : ℤ) : gammaP (gamma6 k) 1 0 = 2 * k := by
  rw [gammaP_gamma6]; simp
@[simp, grind =] theorem gammaP_gamma6_neg_one_zero (k : ℤ) :
    gammaP (gamma6 k) (-1) 0 = 4 + 2 * k := by rw [gammaP_gamma6]; simp; omega
@[simp, grind =] theorem gammaP_gamma6_zero_one (k : ℤ) :
    gammaP (gamma6 k) 0 1 = -2 * k - 2 := by rw [gammaP_gamma6]; simp; omega
@[simp, grind =] theorem gammaP_gamma6_two_zero (k : ℤ) : gammaP (gamma6 k) 2 0 = -4 := by
  rw [gammaP_gamma6]; simp
@[simp, grind =] theorem gammaP_gamma6_neg_two_zero (k : ℤ) : gammaP (gamma6 k) (-2) 0 = 4 := by
  rw [gammaP_gamma6]; simp
@[simp, grind =] theorem gamma6_apply_one_zero (k : ℤ) :
    gamma6 k (dInfMk 1 0) = dInfAut (2 * k) 1 := by rw [gamma6_def]; simp
@[simp, grind =] theorem gamma6_apply_zero_one (k : ℤ) :
    gamma6 k (dInfMk 0 1) = dInfAut (-2 * k - 2) 0 := by
  rw [gamma6_def]; refine congrArg₂ dInfAut (by simp; omega) (by simp)
@[simp, grind =] theorem gamma6_apply_two_zero (k : ℤ) :
    gamma6 k (dInfMk 2 0) = dInfAut (-4) 0 := by
  rw [gamma6_def]; refine congrArg₂ dInfAut (by simp) (by decide)

@[simp, grind =] theorem gammaP_gamma7_one_zero (k : ℤ) : gammaP (gamma7 k) 1 0 = 2 * k := by
  rw [gammaP_gamma7]; simp
@[simp, grind =] theorem gammaP_gamma7_neg_one_zero (k : ℤ) :
    gammaP (gamma7 k) (-1) 0 = 2 * k := by rw [gammaP_gamma7]; simp
@[simp, grind =] theorem gammaP_gamma7_zero_one (k : ℤ) : gammaP (gamma7 k) 0 1 = 2 * k := by
  rw [gammaP_gamma7]; simp
@[simp, grind =] theorem gammaP_gamma7_two_zero (k : ℤ) : gammaP (gamma7 k) 2 0 = 0 := by
  rw [gammaP_gamma7]; simp
@[simp, grind =] theorem gammaP_gamma7_neg_two_zero (k : ℤ) : gammaP (gamma7 k) (-2) 0 = 0 := by
  rw [gammaP_gamma7]; simp
@[simp, grind =] theorem gamma7_apply_one_zero (k : ℤ) :
    gamma7 k (dInfMk 1 0) = dInfAut (2 * k) 1 := by rw [gamma7_def]; simp
@[simp, grind =] theorem gamma7_apply_zero_one (k : ℤ) :
    gamma7 k (dInfMk 0 1) = dInfAut (2 * k) 1 := by rw [gamma7_def]; simp
@[simp, grind =] theorem gamma7_apply_two_zero (k : ℤ) : gamma7 k (dInfMk 2 0) = 1 := by
  rw [gamma7_def]; simp [zmod2_ofNat_two]

@[simp, grind =] theorem gammaP_gamma8_one_zero (k : ℤ) : gammaP (gamma8 k) 1 0 = 2 * k := by
  rw [gammaP_gamma8]; simp
@[simp, grind =] theorem gammaP_gamma8_neg_one_zero (k : ℤ) :
    gammaP (gamma8 k) (-1) 0 = 4 + 2 * k := by rw [gammaP_gamma8]; simp; omega
@[simp, grind =] theorem gammaP_gamma8_zero_one (k : ℤ) : gammaP (gamma8 k) 0 1 = 0 := by
  rw [gammaP_gamma8]; simp
@[simp, grind =] theorem gammaP_gamma8_two_zero (k : ℤ) : gammaP (gamma8 k) 2 0 = -4 := by
  rw [gammaP_gamma8]; simp
@[simp, grind =] theorem gammaP_gamma8_neg_two_zero (k : ℤ) : gammaP (gamma8 k) (-2) 0 = 4 := by
  rw [gammaP_gamma8]; simp
@[simp, grind =] theorem gamma8_apply_one_zero (k : ℤ) :
    gamma8 k (dInfMk 1 0) = dInfAut (2 * k) 1 := by rw [gamma8_def]; simp
@[simp, grind =] theorem gamma8_apply_zero_one (k : ℤ) :
    gamma8 k (dInfMk 0 1) = dInfAut 0 1 := by rw [gamma8_def]; simp
@[simp, grind =] theorem gamma8_apply_two_zero (k : ℤ) :
    gamma8 k (dInfMk 2 0) = dInfAut (-4) 0 := by
  rw [gamma8_def]; refine congrArg₂ dInfAut (by simp) (by decide)

/-- Circle product formula for $\gamma_{(1)}$ in $(a, s)$ coordinates. -/
theorem dInfMk_mul_gamma1_apply (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma1 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign s * b) (s + t) := by
  rw [dInfMk_mul_apply_dInfMk]; simp

/-- Circle product formula for $\gamma_{(2, k)}$ in $(a, s)$ coordinates. -/
theorem dInfMk_mul_gamma2_apply (k a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma2 k (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t +
        zmod2Sign s * k * zmod2ToInt s * zmod2ToInt t) (s + t) := by
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma2, gammaQ_gamma2]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    exact congrArg (fun x ↦ dInfMk x (_ + t)) (by simp; ring)

/-- Circle product formula for $\gamma_{(3)}$ in $(a, s)$ coordinates. -/
theorem dInfMk_mul_gamma3_apply (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma3 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t) := by
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma3, gammaQ_gamma3]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    exact congrArg (fun x ↦ dInfMk x (_ + t)) (by simp [zmod2_one_add_one]; ring)

/-- Circle product formula for $\gamma_{(4, k)}$ in $(a, s)$ coordinates. -/
theorem dInfMk_mul_gamma4_apply (k a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma4 k (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b + zmod2Sign s * k * zmod2ToInt s * zmod2ToInt t) (s + t) := by
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma4, gammaQ_gamma4]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    exact congrArg (fun x ↦ dInfMk x (_ + t)) (by simp [zmod2_one_add_one])

/-- Circle product formula for $\gamma_{(5, k)}$ when $a$ is even. -/
theorem dInfMk_mul_gamma5_apply_of_even (k : ℤ) {a : ℤ} (ha : Even a) (s : ZMod 2)
    (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma5 k (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign s * b) (s + t) := by
  obtain ⟨ℓ, hℓ⟩ := ha
  have ha2 : a % 2 = 0 := by omega
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma5, gammaQ_gamma5, intCast_zmod2_of_emod_zero ha2,
    ite_eq_left ha2]
  simp

/-- Circle product formula for $\gamma_{(5, k)}$ when $a$ is odd. -/
theorem dInfMk_mul_gamma5_apply_of_not_even (k : ℤ) {a : ℤ} (ha : ¬Even a) (s : ZMod 2)
    (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma5 k (dInfMk a s) (dInfMk b t) =
      dInfMk (a - zmod2Sign s * b + zmod2Sign s * (2 * k) * zmod2ToInt t) (s + t) := by
  rw [even_iff_two_dvd] at ha
  have ha1 : a % 2 = 1 := by omega
  have ha0 : a % 2 ≠ 0 := by omega
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma5, gammaQ_gamma5, intCast_zmod2_of_emod_one ha1,
    ite_eq_right ha0, zmod2Sign_add_one]
  exact congrArg (fun x ↦ dInfMk x (s + t)) (by ring)

/-- Circle product formula for $\gamma_{(6, 0)}$ when $a + s$ is even. -/
theorem dInfMk_mul_gamma6_zero_apply_of_even_add (a : ℤ) (s : ZMod 2)
    (h : Even (a + zmod2ToInt s)) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma6 0 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t) := by
  obtain ⟨ℓ, hℓ⟩ := h
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma6, gammaQ_gamma6]
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · have ha : a % 2 = 0 := by simp at hℓ; omega
    simp [ha, intCast_zmod2_of_emod_zero ha]; ring
  · have ha : a % 2 = 1 := by simp at hℓ; omega
    simp [ha, intCast_zmod2_of_emod_one ha, zmod2_one_add_one]; ring

/-- Circle product formula for $\gamma_{(6, 0)}$ when $a + s$ is odd. -/
theorem dInfMk_mul_gamma6_zero_apply_of_not_even_add (a : ℤ) (s : ZMod 2)
    (h : ¬Even (a + zmod2ToInt s)) (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma6 0 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t) := by
  rw [even_iff_two_dvd] at h
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma6, gammaQ_gamma6]
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · have ha : a % 2 = 1 := by simp at h; omega
    simp [ha, intCast_zmod2_of_emod_one ha]; ring
  · have ha : a % 2 = 0 := by simp at h; omega
    simp [ha, intCast_zmod2_of_emod_zero ha]; ring

/-- Circle product formula for $\gamma_{(6, 1)}$ when $a$ is even. -/
theorem dInfMk_mul_gamma6_one_apply_of_even {a : ℤ} (ha : Even a) (s : ZMod 2)
    (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma6 1 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
        4 * zmod2ToInt s * zmod2ToInt t) (s + t) := by
  obtain ⟨ℓ, hℓ⟩ := ha
  have ha2 : a % 2 = 0 := by omega
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma6, gammaQ_gamma6, intCast_zmod2_of_emod_zero ha2]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    exact congrArg (fun x ↦ dInfMk x (_ + t)) (by simp [ha2]; ring)

/-- Circle product formula for $\gamma_{(6, 1)}$ when $a$ is odd. -/
theorem dInfMk_mul_gamma6_one_apply_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2)
    (b : ℤ) (t : ZMod 2) :
    dInfMk a s * gamma6 1 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - 2 * (a - 1) * zmod2ToInt t - zmod2Sign s * b +
        zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by
  rw [even_iff_two_dvd] at ha
  have ha1 : a % 2 = 1 := by omega
  rw [dInfMk_mul_apply_dInfMk, gammaP_gamma6, gammaQ_gamma6, intCast_zmod2_of_emod_one ha1]
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    exact congrArg (fun x ↦ dInfMk x (_ + t)) (by simp [ha1, zmod2_one_add_one]; ring)

/-- Complete classification of $\gamma$-maps on the infinite dihedral group $D_\infty$: every
$\gamma$-map belongs to one of the eight families $\gamma_{(1)}$, $\gamma_{(2, k)}$, $\gamma_{(3)}$,
$\gamma_{(4, k)}$, $\gamma_{(5, k)}$, $\gamma_{(6, k)}$, $\gamma_{(7, k)}$, or $\gamma_{(8, k)}$. -/
theorem gammaMap_dInf_classification (γ : GammaMap (DihedralGroup 0)) :
    γ = gamma1 ∨ (∃ k : ℤ, γ = gamma2 k) ∨ γ = gamma3 ∨ (∃ k : ℤ, γ = gamma4 k) ∨
      (∃ k : ℤ, γ = gamma5 k) ∨ (∃ k : ℤ, γ = gamma6 k) ∨ (∃ k : ℤ, γ = gamma7 k) ∨
      (∃ k : ℤ, γ = gamma8 k) := by
  rcases zmod2_eq_zero_or_one (gammaQ γ 1 0) with hq10 | hq10 <;>
    rcases zmod2_eq_zero_or_one (gammaQ γ 0 1) with hq01 | hq01
  · rcases eq_gamma1_or_gamma2_of_q10_zero_q01_zero hq10 hq01 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases eq_gamma3_or_gamma4_of_q10_zero_q01_one hq10 hq01 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases eq_gamma5_or_gamma6_of_q10_one_q01_zero hq10 hq01 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases eq_gamma7_or_gamma8_of_q10_one_q01_one hq10 hq01 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Parameter space indexing the eight families of $\gamma$-maps on $D_\infty$. -/
inductive GammaFamilyParam : Type
  /-- Parameter for $\gamma_{(1)}$. -/
  | c1 : GammaFamilyParam
  /-- Parameter for $\gamma_{(2, k)}$ ($k \in \mathbb{Z}$). -/
  | c2 (k : ℤ) : GammaFamilyParam
  /-- Parameter for $\gamma_{(3)}$. -/
  | c3 : GammaFamilyParam
  /-- Parameter for $\gamma_{(4, k)}$ ($k \in \mathbb{Z}$). -/
  | c4 (k : ℤ) : GammaFamilyParam
  /-- Parameter for $\gamma_{(5, k)}$ ($k \in \mathbb{Z}$). -/
  | c5 (k : ℤ) : GammaFamilyParam
  /-- Parameter for $\gamma_{(6, k)}$ ($k \in \mathbb{Z}$). -/
  | c6 (k : ℤ) : GammaFamilyParam
  /-- Parameter for $\gamma_{(7, k)}$ ($k \in \mathbb{Z}$). -/
  | c7 (k : ℤ) : GammaFamilyParam
  /-- Parameter for $\gamma_{(8, k)}$ ($k \in \mathbb{Z}$). -/
  | c8 (k : ℤ) : GammaFamilyParam
  deriving DecidableEq

/-- Canonical map sending a parameter in `GammaFamilyParam` to the corresponding bundled
`GammaMap (DihedralGroup 0)`. -/
def gammaOfParam : GammaFamilyParam → GammaMap (DihedralGroup 0)
  | .c1 => gamma1
  | .c2 k => gamma2 k
  | .c3 => gamma3
  | .c4 k => gamma4 k
  | .c5 k => gamma5 k
  | .c6 k => gamma6 k
  | .c7 k => gamma7 k
  | .c8 k => gamma8 k

/-- Definitional equality for `gammaOfParam`. -/
theorem gammaOfParam_def (u : GammaFamilyParam) :
    gammaOfParam u = match u with
      | .c1 => gamma1 | .c2 k => gamma2 k | .c3 => gamma3 | .c4 k => gamma4 k
      | .c5 k => gamma5 k | .c6 k => gamma6 k | .c7 k => gamma7 k | .c8 k => gamma8 k := rfl

@[simp, grind =] theorem gammaOfParam_c1 : gammaOfParam .c1 = gamma1 := rfl
@[simp, grind =] theorem gammaOfParam_c2 (k : ℤ) : gammaOfParam (.c2 k) = gamma2 k := rfl
@[simp, grind =] theorem gammaOfParam_c3 : gammaOfParam .c3 = gamma3 := rfl
@[simp, grind =] theorem gammaOfParam_c4 (k : ℤ) : gammaOfParam (.c4 k) = gamma4 k := rfl
@[simp, grind =] theorem gammaOfParam_c5 (k : ℤ) : gammaOfParam (.c5 k) = gamma5 k := rfl
@[simp, grind =] theorem gammaOfParam_c6 (k : ℤ) : gammaOfParam (.c6 k) = gamma6 k := rfl
@[simp, grind =] theorem gammaOfParam_c7 (k : ℤ) : gammaOfParam (.c7 k) = gamma7 k := rfl
@[simp, grind =] theorem gammaOfParam_c8 (k : ℤ) : gammaOfParam (.c8 k) = gamma8 k := rfl

/-- Surjectivity of `gammaOfParam` onto `GammaMap (DihedralGroup 0)`. -/
theorem gammaOfParam_surjective : Function.Surjective gammaOfParam := fun γ ↦ by
  rcases gammaMap_dInf_classification γ with
    rfl | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨.c1, rfl⟩
  · exact ⟨.c2 k, rfl⟩
  · exact ⟨.c3, rfl⟩
  · exact ⟨.c4 k, rfl⟩
  · exact ⟨.c5 k, rfl⟩
  · exact ⟨.c6 k, rfl⟩
  · exact ⟨.c7 k, rfl⟩
  · exact ⟨.c8 k, rfl⟩

/-- Recover the `GammaFamilyParam` parameter of a $\gamma$-map $\gamma$ on $D_\infty$ from its
values at $(1, 0)$, $(0, 1)$, and $(2, 0)$. -/
def paramOfGamma (γ : GammaMap (DihedralGroup 0)) : GammaFamilyParam :=
  if gammaQ γ 1 0 = 0 then
    if gammaQ γ 0 1 = 0 then
      if gammaP γ 2 0 = 0 then .c1 else .c2 (gammaP γ 0 1)
    else
      if gammaP γ 2 0 = 0 then .c4 (gammaP γ 0 1) else .c3
  else
    if gammaQ γ 0 1 = 0 then
      if gammaP γ 2 0 = 0 then .c5 (gammaP γ 1 0 / 2) else .c6 (gammaP γ 1 0 / 2)
    else
      if gammaP γ 2 0 = 0 then .c7 (gammaP γ 1 0 / 2) else .c8 (gammaP γ 1 0 / 2)

/-- Definitional equality for `paramOfGamma`. -/
theorem paramOfGamma_def (γ : GammaMap (DihedralGroup 0)) :
    paramOfGamma γ =
      if gammaQ γ 1 0 = 0 then
        if gammaQ γ 0 1 = 0 then
          if gammaP γ 2 0 = 0 then .c1 else .c2 (gammaP γ 0 1)
        else
          if gammaP γ 2 0 = 0 then .c4 (gammaP γ 0 1) else .c3
      else
        if gammaQ γ 0 1 = 0 then
          if gammaP γ 2 0 = 0 then .c5 (gammaP γ 1 0 / 2) else .c6 (gammaP γ 1 0 / 2)
        else
          if gammaP γ 2 0 = 0 then .c7 (gammaP γ 1 0 / 2) else .c8 (gammaP γ 1 0 / 2) := rfl

@[simp, grind =] theorem paramOfGamma_gammaOfParam (u : GammaFamilyParam) :
    paramOfGamma (gammaOfParam u) = u := by
  have hdiv : ∀ k : ℤ, 2 * k / 2 = k := fun k ↦ Int.mul_ediv_cancel_left k (by decide)
  cases u <;> simp [paramOfGamma_def, hdiv]

@[simp, grind =] theorem gammaOfParam_paramOfGamma (γ : GammaMap (DihedralGroup 0)) :
    gammaOfParam (paramOfGamma γ) = γ := by
  obtain ⟨u, rfl⟩ := gammaOfParam_surjective γ
  rw [paramOfGamma_gammaOfParam]

/-- Injectivity of `gammaOfParam`, proved by evaluating at $(1, 0)$, $(0, 1)$, and $(2, 0)$. -/
theorem gammaOfParam_injective : Function.Injective gammaOfParam :=
  Function.LeftInverse.injective paramOfGamma_gammaOfParam

/-- Bijectivity of `gammaOfParam : GammaFamilyParam → GammaMap (DihedralGroup 0)`. -/
theorem gammaOfParam_bijective : Function.Bijective gammaOfParam :=
  ⟨gammaOfParam_injective, gammaOfParam_surjective⟩

/-- Canonical equivalence between `GammaFamilyParam` and `GammaMap (DihedralGroup 0)`. -/
def gammaParamEquiv : GammaFamilyParam ≃ GammaMap (DihedralGroup 0) :=
  ⟨gammaOfParam, paramOfGamma, paramOfGamma_gammaOfParam, gammaOfParam_paramOfGamma⟩

@[simp, grind =] theorem gammaParamEquiv_apply (u : GammaFamilyParam) :
    gammaParamEquiv u = gammaOfParam u := rfl

@[simp, grind =] theorem gammaParamEquiv_symm_apply (γ : GammaMap (DihedralGroup 0)) :
    gammaParamEquiv.symm γ = paramOfGamma γ := rfl

end Papers.arxiv_2606_29641

end
