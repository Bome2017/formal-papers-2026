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

public import Papers.arxiv_2606_29641.GammaMaps

/-!
# Equivalence of $\gamma$-Maps on the Infinite Dihedral Group

This module determines the $\mathrm{Aut}(D_\infty)$-orbits (equivalence classes) of $\gamma$-maps
on the infinite dihedral group $D_\infty$ (`DihedralGroup 0`), proved under standard Lean axioms:

1. **Three-point determination of $\gamma$-maps**: every $\gamma$-map on $D_\infty$ is uniquely
   determined by its values at $(1, 0)$, $(0, 1)$, and $(2, 0)$. Both the classification-based
   proof via `paramOfGamma` and Cindy Tsang's direct group-theoretic proof from the functional
   equation $\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ are formalized.
2. **Complete conjugation table**: explicit formulas for $\gamma_{(i)}^{[b, t]}$ across all eight
   families $\gamma_{(1)}, \gamma_{(2, k)}, \gamma_{(3)}, \gamma_{(4, k)}, \gamma_{(5, k)},
   \gamma_{(6, k)}, \gamma_{(7, k)}, \gamma_{(8, k)}$ and all $[b, t] \in \mathrm{Aut}(D_\infty)$
   according to the parity of $b \in \mathbb{Z}$ and $t \in \mathbb{Z}_2$.
3. **Orbit structure and ten-element representative bijection**: singleton orbits for
   $\gamma_{(1)}$ and $\gamma_{(3)}$, pairwise non-equivalences across $\{2, 4, 5, 6\}$, modulo-$2$
   within-family equivalences for $i \in \{2, 4, 5, 6, 7, 8\}$, cross-family equivalences merging
   $\gamma_{(7, k)}$ into $\gamma_{(5, k + 1)}$ and $\gamma_{(8, k)}$ into $\gamma_{(6, k + 1)}$,
   and the computable bijection `gammaMapEquivClassEquivTag : GammaMapEquivClass (DihedralGroup 0)
   ≃ DInfBraceTag` establishing that there are exactly $10$ equivalence classes of $\gamma$-maps on
   $D_\infty$.

## Main declarations

* `Papers.arxiv_2606_29641.gammaMap_dInf_ext_three_points`,
  `Papers.arxiv_2606_29641.gammaMap_dInf_eq_iff_three_points`,
  `Papers.arxiv_2606_29641.gammaMap_dInf_ext_three_points_direct`.
* `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma1`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma2`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma3`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma4`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma5_of_even`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma5_of_not_even`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma6_zero_of_even` through
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma6_one_of_not_even`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma7_of_even`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma7_of_not_even`,
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma8_zero_of_even` through
  `Papers.arxiv_2606_29641.conjAct_dInfAut_gamma8_one_of_not_even`.
* `Papers.arxiv_2606_29641.gammaMap_equiv_gamma1_iff`,
  `Papers.arxiv_2606_29641.gammaMap_equiv_gamma3_iff`,
  `Papers.arxiv_2606_29641.gamma2_equiv_iff` through
  `Papers.arxiv_2606_29641.gamma8_equiv_iff`,
  `Papers.arxiv_2606_29641.equiv_gamma5_zero_gamma7_one` through
  `Papers.arxiv_2606_29641.equiv_gamma6_one_gamma8_zero`.
* `Papers.arxiv_2606_29641.DInfBraceTag`, `Papers.arxiv_2606_29641.repGammaMap`,
  `Papers.arxiv_2606_29641.tagOfGammaMap`,
  `Papers.arxiv_2606_29641.existsUnique_dInfBraceTag_equiv`,
  `Papers.arxiv_2606_29641.repGammaMap_equiv_iff`,
  `Papers.arxiv_2606_29641.gammaMapEquivClassEquivTag`,
  `Papers.arxiv_2606_29641.tagEquivGammaMapEquivClass`,
  `Papers.arxiv_2606_29641.natCard_gammaMapEquivClass_dInf`.

## Source correspondence

* `hsyB20260814.tex`, Section 5, Lemma 5.1 (,
  lines 630–661) and Remark (lines 663–666): `gammaMap_dInf_ext_three_points`,
  `gammaMap_dInf_eq_iff_three_points`, `gammaMap_dInf_ext_three_points_direct`.
* `hsyB20260814.tex`, Section 5, conjugation table (lines 691–729):
  `conjAct_dInfAut_gamma1` through `conjAct_dInfAut_gamma8_one_of_not_even`.
* `hsyB20260814.tex`, Section 5, Theorem 5.2 (,
  lines 668–690, 729–730): `gammaMap_equiv_gamma1_iff`, `gammaMap_equiv_gamma3_iff`,
  `not_equiv_gamma2_gamma4` through `not_equiv_gamma5_gamma6`, `gamma2_equiv_iff` through
  `gamma8_equiv_iff`, `equiv_gamma5_zero_gamma7_one` through `equiv_gamma6_one_gamma8_zero`,
  `DInfBraceTag`, `repGammaMap`, `tagOfGammaMap`, `existsUnique_dInfBraceTag_equiv`,
  `repGammaMap_equiv_iff`, `gammaMapEquivClassEquivTag`, `tagEquivGammaMapEquivClass`,
  `natCard_gammaMapEquivClass_dInf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29641

/-! ### 1. Three-Point Characterization of $\gamma$-Maps on $D_\infty$ -/

/-- Two $\gamma$-maps on $D_\infty$ that agree at $(1, 0)$, $(0, 1)$, and $(2, 0)$ are equal. -/
theorem gammaMap_dInf_ext_three_points {γ₁ γ₂ : GammaMap (DihedralGroup 0)}
    (h10 : γ₁ (dInfMk 1 0) = γ₂ (dInfMk 1 0))
    (h01 : γ₁ (dInfMk 0 1) = γ₂ (dInfMk 0 1))
    (h20 : γ₁ (dInfMk 2 0) = γ₂ (dInfMk 2 0)) : γ₁ = γ₂ := by
  have hp : paramOfGamma γ₁ = paramOfGamma γ₂ := by
    rw [paramOfGamma_def, paramOfGamma_def]
    simp only [gammaP_def, gammaQ_def, h10, h01, h20]
    exact rfl
  rw [← gammaOfParam_paramOfGamma γ₁, ← gammaOfParam_paramOfGamma γ₂, hp]

/-- Equality of $\gamma$-maps on $D_\infty$ is equivalent to equality at $(1, 0)$, $(0, 1)$, and
$(2, 0)$. -/
theorem gammaMap_dInf_eq_iff_three_points {γ₁ γ₂ : GammaMap (DihedralGroup 0)} :
    γ₁ = γ₂ ↔
      γ₁ (dInfMk 1 0) = γ₂ (dInfMk 1 0) ∧
        γ₁ (dInfMk 0 1) = γ₂ (dInfMk 0 1) ∧
        γ₁ (dInfMk 2 0) = γ₂ (dInfMk 2 0) :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩,
   fun ⟨h10, h01, h20⟩ ↦ gammaMap_dInf_ext_three_points h10 h01 h20⟩

private theorem autQ_mul (φ ψ : MulAut (DihedralGroup 0)) :
    autQ (φ * ψ) = autQ φ + autQ ψ := by
  rw [← dInfAut_autP_autQ φ, ← dInfAut_autP_autQ ψ, dInfAut_mul, autQ_dInfAut, autQ_dInfAut,
    autQ_dInfAut]

private theorem gamma_step_rotation (γ : GammaMap (DihedralGroup 0))
    (a : ℤ) (s : ZMod 2) (b : ℤ) :
    γ (dInfMk (a + zmod2Sign s * zmod2Sign (gammaQ γ a s) * b) s) =
      γ (dInfMk a s) * γ (dInfMk b 0) := by
  have hmul : dInfMk a s * γ (dInfMk a s) (dInfMk b 0) =
      dInfMk (a + zmod2Sign s * zmod2Sign (gammaQ γ a s) * b) s := by
    rw [apply_dInfMk_eq_dInfAut γ a s, dInfAut_apply_dInfMk, dInfMk_mul, zmod2ToInt_zero,
      mul_zero, add_zero, add_zero]
    exact congrArg (fun x ↦ dInfMk x s) (by ring)
  rw [← hmul, γ.map_mul_apply]

private theorem gammaQ_two_zero_eq_zero_direct (γ : GammaMap (DihedralGroup 0))
    (hq10 : gammaQ γ 1 0 = 1) : gammaQ γ 2 0 = 0 := by
  have hqm1 : gammaQ γ (-1) 0 = 1 := by
    rcases zmod2_eq_zero_or_one (gammaQ γ (-1) 0) with hm | hm
    · have h0 := congrArg autQ (gamma_step_rotation γ (-1) 0 1)
      rw [hm, autQ_mul, ← gammaQ_def, ← gammaQ_def, ← gammaQ_def, hm, hq10] at h0
      simp only [zmod2Sign_zero, mul_one, neg_add_cancel, gammaQ_zero_zero, zero_add] at h0
      exact absurd h0 (by decide)
    · exact hm
  have h2 := congrArg autQ (gamma_step_rotation γ 1 0 (-1))
  rw [hq10, autQ_mul, ← gammaQ_def, ← gammaQ_def, ← gammaQ_def, hq10, hqm1] at h2
  have harg : (1 : ℤ) + zmod2Sign 0 * zmod2Sign 1 * (-1) = 2 := by decide
  rw [harg] at h2
  exact h2.trans (by decide)

/-- Direct proof that $\gamma$-maps on $D_\infty$ are determined by their values at $(1, 0)$,
$(0, 1)$, and $(2, 0)$, argued directly from the functional equation
$\gamma(a \cdot \gamma(a)(b)) = \gamma(a) \circ \gamma(b)$ without appealing to the explicit
eight-family classification. -/
theorem gammaMap_dInf_ext_three_points_direct {γ₁ γ₂ : GammaMap (DihedralGroup 0)}
    (h10 : γ₁ (dInfMk 1 0) = γ₂ (dInfMk 1 0))
    (h01 : γ₁ (dInfMk 0 1) = γ₂ (dInfMk 0 1))
    (h20 : γ₁ (dInfMk 2 0) = γ₂ (dInfMk 2 0)) : γ₁ = γ₂ := by
  have hq10_eq : gammaQ γ₁ 1 0 = gammaQ γ₂ 1 0 := by rw [gammaQ_def, gammaQ_def, h10]
  have hq01_eq : gammaQ γ₁ 0 1 = gammaQ γ₂ 0 1 := by rw [gammaQ_def, gammaQ_def, h01]
  have h00 : γ₁ (dInfMk 0 0) = γ₂ (dInfMk 0 0) := by simp
  have hrot : ∀ b : ℤ, γ₁ (dInfMk b 0) = γ₂ (dInfMk b 0) := by
    rcases zmod2_eq_zero_or_one (gammaQ γ₁ 1 0) with hq10 | hq10
    · have hq10' : gammaQ γ₂ 1 0 = 0 := hq10_eq.symm.trans hq10
      have hstep1 : ∀ b : ℤ, γ₁ (dInfMk (b + 1) 0) = γ₁ (dInfMk 1 0) * γ₁ (dInfMk b 0) :=
        fun b ↦ by
          simpa [hq10, add_comm] using gamma_step_rotation γ₁ 1 0 b
      have hstep2 : ∀ b : ℤ, γ₂ (dInfMk (b + 1) 0) = γ₂ (dInfMk 1 0) * γ₂ (dInfMk b 0) :=
        fun b ↦ by
          simpa [hq10', add_comm] using gamma_step_rotation γ₂ 1 0 b
      intro b
      induction b using Int.induction_on with
      | zero => exact h00
      | succ n hn => rw [hstep1, hstep2, h10, hn]
      | pred n hn =>
        apply mul_left_cancel (a := γ₁ (dInfMk 1 0))
        rw [← hstep1 (-↑n - 1), h10, ← hstep2 (-↑n - 1), sub_add_cancel, hn]
    · have hq10' : gammaQ γ₂ 1 0 = 1 := hq10_eq.symm.trans hq10
      have hq20_1 : gammaQ γ₁ 2 0 = 0 := gammaQ_two_zero_eq_zero_direct γ₁ hq10
      have hq20_2 : gammaQ γ₂ 2 0 = 0 := gammaQ_two_zero_eq_zero_direct γ₂ hq10'
      have hstep1 : ∀ b : ℤ, γ₁ (dInfMk (b + 2) 0) = γ₁ (dInfMk 2 0) * γ₁ (dInfMk b 0) :=
        fun b ↦ by
          simpa [hq20_1, add_comm] using gamma_step_rotation γ₁ 2 0 b
      have hstep2 : ∀ b : ℤ, γ₂ (dInfMk (b + 2) 0) = γ₂ (dInfMk 2 0) * γ₂ (dInfMk b 0) :=
        fun b ↦ by
          simpa [hq20_2, add_comm] using gamma_step_rotation γ₂ 2 0 b
      have hpair : ∀ b : ℤ,
          γ₁ (dInfMk b 0) = γ₂ (dInfMk b 0) ∧ γ₁ (dInfMk (b + 1) 0) = γ₂ (dInfMk (b + 1) 0) := by
        intro b
        induction b using Int.induction_on with
        | zero => exact ⟨h00, by simpa using h10⟩
        | succ n hn =>
          refine ⟨hn.2, ?_⟩
          rw [show (↑n : ℤ) + 1 + 1 = ↑n + 2 by ring, hstep1, hstep2, h20, hn.1]
        | pred n hn =>
          refine ⟨?_, by simpa [sub_add_cancel] using hn.1⟩
          apply mul_left_cancel (a := γ₁ (dInfMk 2 0))
          rw [← hstep1 (-↑n - 1), h20, ← hstep2 (-↑n - 1),
            show (-↑n : ℤ) - 1 + 2 = -↑n + 1 by ring, hn.2]
      exact fun b ↦ (hpair b).1
  have hrefl : ∀ a : ℤ, γ₁ (dInfMk a 1) = γ₂ (dInfMk a 1) := fun a ↦ by
    let c : ℤ := -zmod2Sign (gammaQ γ₁ 0 1) * a
    have hc1 : 0 + zmod2Sign 1 * zmod2Sign (gammaQ γ₁ 0 1) * c = a := by
      change 0 + (-1 : ℤ) * zmod2Sign (gammaQ γ₁ 0 1) * (-zmod2Sign (gammaQ γ₁ 0 1) * a) = a
      calc _ = (zmod2Sign (gammaQ γ₁ 0 1) * zmod2Sign (gammaQ γ₁ 0 1)) * a := by ring
        _ = a := by rw [zmod2Sign_mul_self, one_mul]
    have hc2 : 0 + zmod2Sign 1 * zmod2Sign (gammaQ γ₂ 0 1) * c = a := by rw [← hq01_eq, hc1]
    have hs1 := gamma_step_rotation γ₁ 0 1 c
    have hs2 := gamma_step_rotation γ₂ 0 1 c
    rw [hc1] at hs1
    rw [hc2] at hs2
    rw [hs1, hs2, h01, hrot c]
  apply GammaMap.ext; intro g
  rw [← dInfMk_dInfFst_dInfSnd g]
  rcases zmod2_eq_zero_or_one (dInfSnd g) with hs | hs <;> rw [hs]
  · exact hrot (dInfFst g)
  · exact hrefl (dInfFst g)

/-! ### 2. Complete Conjugation Table of $\gamma_{(i)}^{[b, t]}$ -/

private theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem exists_two_mul_of_even {b : ℤ} (hb : Even b) : ∃ ℓ : ℤ, b = 2 * ℓ :=
  let ⟨ℓ, hℓ⟩ := hb; ⟨ℓ, by omega⟩

private theorem exists_two_mul_add_one_of_not_even {b : ℤ} (hb : ¬Even b) :
    ∃ ℓ : ℤ, b = 2 * ℓ + 1 := by
  rw [even_iff_two_dvd] at hb
  exact ⟨(b - 1) / 2, by omega⟩

private theorem gammaMap_dInf_ext_three_pq {γ₁ γ₂ : GammaMap (DihedralGroup 0)}
    (hp10 : gammaP γ₁ 1 0 = gammaP γ₂ 1 0) (hq10 : gammaQ γ₁ 1 0 = gammaQ γ₂ 1 0)
    (hp01 : gammaP γ₁ 0 1 = gammaP γ₂ 0 1) (hq01 : gammaQ γ₁ 0 1 = gammaQ γ₂ 0 1)
    (hp20 : gammaP γ₁ 2 0 = gammaP γ₂ 2 0) (hq20 : gammaQ γ₁ 2 0 = gammaQ γ₂ 2 0) :
    γ₁ = γ₂ := by
  apply gammaMap_dInf_ext_three_points <;>
    rw [apply_dInfMk_eq_dInfAut γ₁, apply_dInfMk_eq_dInfAut γ₂]
  · rw [hp10, hq10]
  · rw [hp01, hq01]
  · rw [hp20, hq20]

private theorem conjAct_dInfAut_zero_eq_of_pq {γ δ : GammaMap (DihedralGroup 0)} {b : ℤ}
    (hp10 : gammaP γ 1 0 - b + zmod2Sign (gammaQ γ 1 0) * b = gammaP δ 1 0)
    (hq10 : gammaQ γ 1 0 = gammaQ δ 1 0)
    (hp01 : gammaP γ b 1 - b + zmod2Sign (gammaQ γ b 1) * b = gammaP δ 0 1)
    (hq01 : gammaQ γ b 1 = gammaQ δ 0 1)
    (hp20 : gammaP γ 2 0 - b + zmod2Sign (gammaQ γ 2 0) * b = gammaP δ 2 0)
    (hq20 : gammaQ γ 2 0 = gammaQ δ 2 0) :
    γ.conjAct (dInfAut b 0) = δ := by
  refine gammaMap_dInf_ext_three_pq ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [gammaP_conjAct_dInfAut] using hp10
  · simpa [gammaQ_conjAct_dInfAut] using hq10
  · simpa [gammaP_conjAct_dInfAut] using hp01
  · simpa [gammaQ_conjAct_dInfAut] using hq01
  · simpa [gammaP_conjAct_dInfAut] using hp20
  · simpa [gammaQ_conjAct_dInfAut] using hq20

private theorem conjAct_dInfAut_one_eq_of_pq {γ δ : GammaMap (DihedralGroup 0)} {b : ℤ}
    (hp10 : -gammaP γ (-1) 0 + b + zmod2Sign (gammaQ γ (-1) 0 + 1) * b = gammaP δ 1 0)
    (hq10 : gammaQ γ (-1) 0 = gammaQ δ 1 0)
    (hp01 : -gammaP γ b 1 + b + zmod2Sign (gammaQ γ b 1 + 1) * b = gammaP δ 0 1)
    (hq01 : gammaQ γ b 1 = gammaQ δ 0 1)
    (hp20 : -gammaP γ (-2) 0 + b + zmod2Sign (gammaQ γ (-2) 0 + 1) * b = gammaP δ 2 0)
    (hq20 : gammaQ γ (-2) 0 = gammaQ δ 2 0) :
    γ.conjAct (dInfAut b 1) = δ := by
  refine gammaMap_dInf_ext_three_pq ?_ ?_ ?_ ?_ ?_ ?_
  · rw [gammaP_conjAct_dInfAut]; simpa [sub_eq_add_neg] using hp10
  · simpa [gammaQ_conjAct_dInfAut] using hq10
  · rw [gammaP_conjAct_dInfAut]; simpa [sub_eq_add_neg] using hp01
  · simpa [gammaQ_conjAct_dInfAut] using hq01
  · rw [gammaP_conjAct_dInfAut]; simpa [sub_eq_add_neg] using hp20
  · simpa [gammaQ_conjAct_dInfAut] using hq20

/-- Conjugating $\gamma_{(1)}$ by any $[b, t] \in \mathrm{Aut}(D_\infty)$ fixes $\gamma_{(1)}$. -/
@[simp, grind =] theorem conjAct_dInfAut_gamma1 (b : ℤ) (t : ZMod 2) :
    gamma1.conjAct (dInfAut b t) = gamma1 := by
  ext g; simp

/-- Conjugating $\gamma_{(2, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ yields
$\gamma_{(2, (-1)^t (k + 2 b))}$. -/
@[simp, grind =] theorem conjAct_dInfAut_gamma2 (k b : ℤ) (t : ZMod 2) :
    (gamma2 k).conjAct (dInfAut b t) = gamma2 (zmod2Sign t * (k + 2 * b)) := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp) (by simp)
      (by simp [gammaP_gamma2]) (by simp) (by simp) (by simp)
  · exact conjAct_dInfAut_one_eq_of_pq (by simp) (by simp)
      (by simp [gammaP_gamma2]) (by simp) (by simp) (by simp)

/-- Conjugating $\gamma_{(3)}$ by any $[b, t] \in \mathrm{Aut}(D_\infty)$ fixes $\gamma_{(3)}$. -/
@[simp, grind =] theorem conjAct_dInfAut_gamma3 (b : ℤ) (t : ZMod 2) :
    gamma3.conjAct (dInfAut b t) = gamma3 := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp) (by simp)
      (by simp [gammaP_gamma3]; ring) (by simp) (by simp) (by simp)
  · exact conjAct_dInfAut_one_eq_of_pq (by simp) (by simp)
      (by simp [gammaP_gamma3, zmod2_one_add_one]; ring) (by simp) (by simp) (by simp)

/-- Conjugating $\gamma_{(4, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ yields
$\gamma_{(4, (-1)^t (k - 2 b))}$. -/
@[simp, grind =] theorem conjAct_dInfAut_gamma4 (k b : ℤ) (t : ZMod 2) :
    (gamma4 k).conjAct (dInfAut b t) = gamma4 (zmod2Sign t * (k - 2 * b)) := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp) (by simp)
      (by simp; ring) (by simp) (by simp) (by simp)
  · exact conjAct_dInfAut_one_eq_of_pq (by simp) (by simp)
      (by simp [zmod2_one_add_one]; ring) (by simp) (by simp) (by simp)

/-- Conjugating $\gamma_{(5, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ with $b$ even yields
$\gamma_{(5, (-1)^t (k - b))}$. -/
theorem conjAct_dInfAut_gamma5_of_even (k : ℤ) {b : ℤ} (hb : Even b) (t : ZMod 2) :
    (gamma5 k).conjAct (dInfAut b t) = gamma5 (zmod2Sign t * (k - b)) := by
  obtain ⟨ℓ, rfl⟩ := exists_two_mul_of_even hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp; ring) (by simp)
      (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])
  · exact conjAct_dInfAut_one_eq_of_pq (by simp [zmod2_one_add_one]; ring) (by simp)
      (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])

/-- Conjugating $\gamma_{(5, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ with $b$ odd yields
$\gamma_{(7, (-1)^t (k - b))}$. -/
theorem conjAct_dInfAut_gamma5_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) (t : ZMod 2) :
    (gamma5 k).conjAct (dInfAut b t) = gamma7 (zmod2Sign t * (k - b)) := by
  obtain ⟨ℓ, rfl⟩ := exists_two_mul_add_one_of_not_even hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp; ring) (by simp)
      (by simp [zmod2_two]; ring) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])
  · exact conjAct_dInfAut_one_eq_of_pq (by simp [zmod2_one_add_one]; ring) (by simp)
      (by simp [zmod2_two, zmod2_one_add_one]; ring) (by simp [zmod2_two])
      (by simp [zmod2_two]) (by simp [zmod2_two])

/-- Unified formula for $\gamma_{(6, k)}^{[b, t]}$ when $b$ is even:
$\gamma_{(6, k)}^{[b, t]} = \gamma_{(6, (-1)^t (k - b) - 2 t)}$. -/
theorem conjAct_dInfAut_gamma6_of_even (k : ℤ) {b : ℤ} (hb : Even b) (t : ZMod 2) :
    (gamma6 k).conjAct (dInfAut b t) = gamma6 (zmod2Sign t * (k - b) - 2 * zmod2ToInt t) := by
  obtain ⟨ℓ, rfl⟩ := exists_two_mul_of_even hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp; ring) (by simp)
      (by simp [zmod2_two]; ring) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])
  · exact conjAct_dInfAut_one_eq_of_pq (by simp [zmod2_one_add_one]; ring) (by simp)
      (by simp [zmod2_two]; ring) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])

/-- Unified formula for $\gamma_{(6, k)}^{[b, t]}$ when $b$ is odd:
$\gamma_{(6, k)}^{[b, t]} = \gamma_{(8, (-1)^t (k - b) - 2 t)}$. -/
theorem conjAct_dInfAut_gamma6_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) (t : ZMod 2) :
    (gamma6 k).conjAct (dInfAut b t) = gamma8 (zmod2Sign t * (k - b) - 2 * zmod2ToInt t) := by
  obtain ⟨ℓ, rfl⟩ := exists_two_mul_add_one_of_not_even hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · exact conjAct_dInfAut_zero_eq_of_pq (by simp; ring) (by simp)
      (by simp [zmod2_two]; ring) (by simp [zmod2_two]) (by simp [zmod2_two]) (by simp [zmod2_two])
  · exact conjAct_dInfAut_one_eq_of_pq (by simp [zmod2_one_add_one]; ring) (by simp)
      (by simp [zmod2_two, zmod2_one_add_one]; ring) (by simp [zmod2_two])
      (by simp [zmod2_two]; ring) (by simp [zmod2_two])

/-- Conjugating $\gamma_{(6, k)}$ by $[b, 0]$ with $b$ even yields $\gamma_{(6, k - b)}$. -/
theorem conjAct_dInfAut_gamma6_zero_of_even (k : ℤ) {b : ℤ} (hb : Even b) :
    (gamma6 k).conjAct (dInfAut b 0) = gamma6 (k - b) := by
  simpa using conjAct_dInfAut_gamma6_of_even k hb 0

/-- Conjugating $\gamma_{(6, k)}$ by $[b, 1]$ with $b$ even yields $\gamma_{(6, -k + b - 2)}$. -/
theorem conjAct_dInfAut_gamma6_one_of_even (k : ℤ) {b : ℤ} (hb : Even b) :
    (gamma6 k).conjAct (dInfAut b 1) = gamma6 (-k + b - 2) := by
  rw [conjAct_dInfAut_gamma6_of_even k hb 1]
  exact congrArg gamma6 (by simp; ring)

/-- Conjugating $\gamma_{(6, k)}$ by $[b, 0]$ with $b$ odd yields $\gamma_{(8, k - b)}$. -/
theorem conjAct_dInfAut_gamma6_zero_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) :
    (gamma6 k).conjAct (dInfAut b 0) = gamma8 (k - b) := by
  simpa using conjAct_dInfAut_gamma6_of_not_even k hb 0

/-- Conjugating $\gamma_{(6, k)}$ by $[b, 1]$ with $b$ odd yields $\gamma_{(8, -k + b - 2)}$. -/
theorem conjAct_dInfAut_gamma6_one_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) :
    (gamma6 k).conjAct (dInfAut b 1) = gamma8 (-k + b - 2) := by
  rw [conjAct_dInfAut_gamma6_of_not_even k hb 1]
  exact congrArg gamma8 (by simp; ring)

private theorem gamma7_eq_conjAct_gamma5 (k : ℤ) :
    gamma7 k = (gamma5 (k + 1)).conjAct (dInfAut 1 0) := by
  have h1 : ¬Even (1 : ℤ) := by decide
  simpa using (conjAct_dInfAut_gamma5_of_not_even (k + 1) h1 0).symm

private theorem gamma8_eq_conjAct_gamma6 (k : ℤ) :
    gamma8 k = (gamma6 (k + 1)).conjAct (dInfAut 1 0) := by
  have h1 : ¬Even (1 : ℤ) := by decide
  simpa using (conjAct_dInfAut_gamma6_zero_of_not_even (k + 1) h1).symm

/-- Conjugating $\gamma_{(7, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ with $b$ even yields
$\gamma_{(7, (-1)^t (k - b))}$. -/
theorem conjAct_dInfAut_gamma7_of_even (k : ℤ) {b : ℤ} (hb : Even b) (t : ZMod 2) :
    (gamma7 k).conjAct (dInfAut b t) = gamma7 (zmod2Sign t * (k - b)) := by
  have h1b : ¬Even (1 + b) := by rw [even_iff_two_dvd] at hb ⊢; omega
  rw [gamma7_eq_conjAct_gamma5 k, GammaMap.conjAct_mul, dInfAut_mul, zmod2Sign_zero, one_mul,
    zero_add, conjAct_dInfAut_gamma5_of_not_even (k + 1) h1b t]
  exact congrArg gamma7 (by ring)

/-- Conjugating $\gamma_{(7, k)}$ by $[b, t] \in \mathrm{Aut}(D_\infty)$ with $b$ odd yields
$\gamma_{(5, (-1)^t (k - b))}$. -/
theorem conjAct_dInfAut_gamma7_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) (t : ZMod 2) :
    (gamma7 k).conjAct (dInfAut b t) = gamma5 (zmod2Sign t * (k - b)) := by
  have h1b : Even (1 + b) := by rw [even_iff_two_dvd] at hb ⊢; omega
  rw [gamma7_eq_conjAct_gamma5 k, GammaMap.conjAct_mul, dInfAut_mul, zmod2Sign_zero, one_mul,
    zero_add, conjAct_dInfAut_gamma5_of_even (k + 1) h1b t]
  exact congrArg gamma5 (by ring)

/-- Unified formula for $\gamma_{(8, k)}^{[b, t]}$ when $b$ is even:
$\gamma_{(8, k)}^{[b, t]} = \gamma_{(8, (-1)^t (k - b) - 2 t)}$. -/
theorem conjAct_dInfAut_gamma8_of_even (k : ℤ) {b : ℤ} (hb : Even b) (t : ZMod 2) :
    (gamma8 k).conjAct (dInfAut b t) = gamma8 (zmod2Sign t * (k - b) - 2 * zmod2ToInt t) := by
  have h1b : ¬Even (1 + b) := by rw [even_iff_two_dvd] at hb ⊢; omega
  rw [gamma8_eq_conjAct_gamma6 k, GammaMap.conjAct_mul, dInfAut_mul, zmod2Sign_zero, one_mul,
    zero_add, conjAct_dInfAut_gamma6_of_not_even (k + 1) h1b t]
  exact congrArg gamma8 (by ring)

/-- Unified formula for $\gamma_{(8, k)}^{[b, t]}$ when $b$ is odd:
$\gamma_{(8, k)}^{[b, t]} = \gamma_{(6, (-1)^t (k - b) - 2 t)}$. -/
theorem conjAct_dInfAut_gamma8_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) (t : ZMod 2) :
    (gamma8 k).conjAct (dInfAut b t) = gamma6 (zmod2Sign t * (k - b) - 2 * zmod2ToInt t) := by
  have h1b : Even (1 + b) := by rw [even_iff_two_dvd] at hb ⊢; omega
  rw [gamma8_eq_conjAct_gamma6 k, GammaMap.conjAct_mul, dInfAut_mul, zmod2Sign_zero, one_mul,
    zero_add, conjAct_dInfAut_gamma6_of_even (k + 1) h1b t]
  exact congrArg gamma6 (by ring)

/-- Conjugating $\gamma_{(8, k)}$ by $[b, 0]$ with $b$ even yields $\gamma_{(8, k - b)}$. -/
theorem conjAct_dInfAut_gamma8_zero_of_even (k : ℤ) {b : ℤ} (hb : Even b) :
    (gamma8 k).conjAct (dInfAut b 0) = gamma8 (k - b) := by
  simpa using conjAct_dInfAut_gamma8_of_even k hb 0

/-- Conjugating $\gamma_{(8, k)}$ by $[b, 1]$ with $b$ even yields $\gamma_{(8, -k + b - 2)}$. -/
theorem conjAct_dInfAut_gamma8_one_of_even (k : ℤ) {b : ℤ} (hb : Even b) :
    (gamma8 k).conjAct (dInfAut b 1) = gamma8 (-k + b - 2) := by
  rw [conjAct_dInfAut_gamma8_of_even k hb 1]
  exact congrArg gamma8 (by simp; ring)

/-- Conjugating $\gamma_{(8, k)}$ by $[b, 0]$ with $b$ odd yields $\gamma_{(6, k - b)}$. -/
theorem conjAct_dInfAut_gamma8_zero_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) :
    (gamma8 k).conjAct (dInfAut b 0) = gamma6 (k - b) := by
  simpa using conjAct_dInfAut_gamma8_of_not_even k hb 0

/-- Conjugating $\gamma_{(8, k)}$ by $[b, 1]$ with $b$ odd yields $\gamma_{(6, -k + b - 2)}$. -/
theorem conjAct_dInfAut_gamma8_one_of_not_even (k : ℤ) {b : ℤ} (hb : ¬Even b) :
    (gamma8 k).conjAct (dInfAut b 1) = gamma6 (-k + b - 2) := by
  rw [conjAct_dInfAut_gamma8_of_not_even k hb 1]
  exact congrArg gamma6 (by simp; ring)

/-! ### 3. Ten-Element Index Type, Orbit Invariants, and Equivalence Relations -/

/-- Index type for the ten equivalence classes of $\gamma$-maps and isomorphism classes of skew left
braces with additive group $D_\infty$. -/
inductive DInfBraceTag : Type
  /-- Class $(1)$, represented by $\gamma_{(1)}$. -/
  | c1 : DInfBraceTag
  /-- Class $(2, 0)$, represented by $\gamma_{(2, 0)}$. -/
  | c20 : DInfBraceTag
  /-- Class $(2, 1)$, represented by $\gamma_{(2, 1)}$. -/
  | c21 : DInfBraceTag
  /-- Class $(3)$, represented by $\gamma_{(3)}$. -/
  | c3 : DInfBraceTag
  /-- Class $(4, 0)$, represented by $\gamma_{(4, 0)}$. -/
  | c40 : DInfBraceTag
  /-- Class $(4, 1)$, represented by $\gamma_{(4, 1)}$. -/
  | c41 : DInfBraceTag
  /-- Class $(5, 0)$, represented by $\gamma_{(5, 0)}$. -/
  | c50 : DInfBraceTag
  /-- Class $(5, 1)$, represented by $\gamma_{(5, 1)}$. -/
  | c51 : DInfBraceTag
  /-- Class $(6, 0)$, represented by $\gamma_{(6, 0)}$. -/
  | c60 : DInfBraceTag
  /-- Class $(6, 1)$, represented by $\gamma_{(6, 1)}$. -/
  | c61 : DInfBraceTag
  deriving DecidableEq, Repr

/-- Default element `.c1` of `DInfBraceTag`. -/
instance instInhabitedDInfBraceTag : Inhabited DInfBraceTag := ⟨.c1⟩

/-- Explicit `Fintype` instance on the ten-element index type `DInfBraceTag`. -/
instance instFintypeDInfBraceTag : Fintype DInfBraceTag where
  elems := {.c1, .c20, .c21, .c3, .c40, .c41, .c50, .c51, .c60, .c61}
  complete x := by cases x <;> decide

/-- `DInfBraceTag` has `Fintype.card` equal to $10$. -/
@[simp, grind =] theorem card_dInfBraceTag : Fintype.card DInfBraceTag = 10 := rfl

/-- `DInfBraceTag` has `Nat.card` equal to $10$. -/
theorem natCard_dInfBraceTag : Nat.card DInfBraceTag = 10 := by
  rw [Nat.card_eq_fintype_card, card_dInfBraceTag]

/-- Canonical representative $\gamma$-map on $D_\infty$ for each of the ten classes in
`DInfBraceTag`. -/
def repGammaMap : DInfBraceTag → GammaMap (DihedralGroup 0)
  | .c1 => gamma1
  | .c20 => gamma2 0
  | .c21 => gamma2 1
  | .c3 => gamma3
  | .c40 => gamma4 0
  | .c41 => gamma4 1
  | .c50 => gamma5 0
  | .c51 => gamma5 1
  | .c60 => gamma6 0
  | .c61 => gamma6 1

/-- Definitional equality for `repGammaMap`. -/
theorem repGammaMap_def (i : DInfBraceTag) :
    repGammaMap i = match i with
      | .c1 => gamma1 | .c20 => gamma2 0 | .c21 => gamma2 1 | .c3 => gamma3
      | .c40 => gamma4 0 | .c41 => gamma4 1 | .c50 => gamma5 0 | .c51 => gamma5 1
      | .c60 => gamma6 0 | .c61 => gamma6 1 := rfl

@[simp, grind =] theorem repGammaMap_c1 : repGammaMap .c1 = gamma1 := rfl
@[simp, grind =] theorem repGammaMap_c20 : repGammaMap .c20 = gamma2 0 := rfl
@[simp, grind =] theorem repGammaMap_c21 : repGammaMap .c21 = gamma2 1 := rfl
@[simp, grind =] theorem repGammaMap_c3 : repGammaMap .c3 = gamma3 := rfl
@[simp, grind =] theorem repGammaMap_c40 : repGammaMap .c40 = gamma4 0 := rfl
@[simp, grind =] theorem repGammaMap_c41 : repGammaMap .c41 = gamma4 1 := rfl
@[simp, grind =] theorem repGammaMap_c50 : repGammaMap .c50 = gamma5 0 := rfl
@[simp, grind =] theorem repGammaMap_c51 : repGammaMap .c51 = gamma5 1 := rfl
@[simp, grind =] theorem repGammaMap_c60 : repGammaMap .c60 = gamma6 0 := rfl
@[simp, grind =] theorem repGammaMap_c61 : repGammaMap .c61 = gamma6 1 := rfl

/-- Assign to each `GammaFamilyParam` parameter the `DInfBraceTag` of its
$\mathrm{Aut}(D_\infty)$-orbit representative. -/
def tagOfParam : GammaFamilyParam → DInfBraceTag
  | .c1 => .c1
  | .c2 k => if k % 2 = 0 then .c20 else .c21
  | .c3 => .c3
  | .c4 k => if k % 2 = 0 then .c40 else .c41
  | .c5 k => if k % 2 = 0 then .c50 else .c51
  | .c6 k => if k % 2 = 0 then .c60 else .c61
  | .c7 k => if k % 2 = 0 then .c51 else .c50
  | .c8 k => if k % 2 = 0 then .c61 else .c60

/-- Definitional equality for `tagOfParam`. -/
theorem tagOfParam_def (u : GammaFamilyParam) :
    tagOfParam u = match u with
      | .c1 => .c1
      | .c2 k => if k % 2 = 0 then .c20 else .c21
      | .c3 => .c3
      | .c4 k => if k % 2 = 0 then .c40 else .c41
      | .c5 k => if k % 2 = 0 then .c50 else .c51
      | .c6 k => if k % 2 = 0 then .c60 else .c61
      | .c7 k => if k % 2 = 0 then .c51 else .c50
      | .c8 k => if k % 2 = 0 then .c61 else .c60 := rfl

@[simp, grind =] theorem tagOfParam_c1 : tagOfParam .c1 = .c1 := rfl
@[simp, grind =] theorem tagOfParam_c2 (k : ℤ) :
    tagOfParam (.c2 k) = if k % 2 = 0 then .c20 else .c21 := rfl
@[simp, grind =] theorem tagOfParam_c3 : tagOfParam .c3 = .c3 := rfl
@[simp, grind =] theorem tagOfParam_c4 (k : ℤ) :
    tagOfParam (.c4 k) = if k % 2 = 0 then .c40 else .c41 := rfl
@[simp, grind =] theorem tagOfParam_c5 (k : ℤ) :
    tagOfParam (.c5 k) = if k % 2 = 0 then .c50 else .c51 := rfl
@[simp, grind =] theorem tagOfParam_c6 (k : ℤ) :
    tagOfParam (.c6 k) = if k % 2 = 0 then .c60 else .c61 := rfl
@[simp, grind =] theorem tagOfParam_c7 (k : ℤ) :
    tagOfParam (.c7 k) = if k % 2 = 0 then .c51 else .c50 := rfl
@[simp, grind =] theorem tagOfParam_c8 (k : ℤ) :
    tagOfParam (.c8 k) = if k % 2 = 0 then .c61 else .c60 := rfl

/-- Computable classification map assigning to each $\gamma$-map on $D_\infty$ the unique
`DInfBraceTag` indexing its $\mathrm{Aut}(D_\infty)$-equivalence class. -/
def tagOfGammaMap (γ : GammaMap (DihedralGroup 0)) : DInfBraceTag :=
  tagOfParam (paramOfGamma γ)

/-- Definitional equality for `tagOfGammaMap`. -/
theorem tagOfGammaMap_def (γ : GammaMap (DihedralGroup 0)) :
    tagOfGammaMap γ = tagOfParam (paramOfGamma γ) := rfl

@[simp, grind =] theorem tagOfGammaMap_gammaOfParam (u : GammaFamilyParam) :
    tagOfGammaMap (gammaOfParam u) = tagOfParam u := by
  rw [tagOfGammaMap_def, paramOfGamma_gammaOfParam]

@[simp, grind =] theorem tagOfGammaMap_gamma1 : tagOfGammaMap gamma1 = .c1 :=
  tagOfGammaMap_gammaOfParam .c1
@[simp, grind =] theorem tagOfGammaMap_gamma2 (k : ℤ) :
    tagOfGammaMap (gamma2 k) = if k % 2 = 0 then .c20 else .c21 :=
  tagOfGammaMap_gammaOfParam (.c2 k)
@[simp, grind =] theorem tagOfGammaMap_gamma3 : tagOfGammaMap gamma3 = .c3 :=
  tagOfGammaMap_gammaOfParam .c3
@[simp, grind =] theorem tagOfGammaMap_gamma4 (k : ℤ) :
    tagOfGammaMap (gamma4 k) = if k % 2 = 0 then .c40 else .c41 :=
  tagOfGammaMap_gammaOfParam (.c4 k)
@[simp, grind =] theorem tagOfGammaMap_gamma5 (k : ℤ) :
    tagOfGammaMap (gamma5 k) = if k % 2 = 0 then .c50 else .c51 :=
  tagOfGammaMap_gammaOfParam (.c5 k)
@[simp, grind =] theorem tagOfGammaMap_gamma6 (k : ℤ) :
    tagOfGammaMap (gamma6 k) = if k % 2 = 0 then .c60 else .c61 :=
  tagOfGammaMap_gammaOfParam (.c6 k)
@[simp, grind =] theorem tagOfGammaMap_gamma7 (k : ℤ) :
    tagOfGammaMap (gamma7 k) = if k % 2 = 0 then .c51 else .c50 :=
  tagOfGammaMap_gammaOfParam (.c7 k)
@[simp, grind =] theorem tagOfGammaMap_gamma8 (k : ℤ) :
    tagOfGammaMap (gamma8 k) = if k % 2 = 0 then .c61 else .c60 :=
  tagOfGammaMap_gammaOfParam (.c8 k)

/-- `tagOfGammaMap` is a left inverse to `repGammaMap`. -/
@[simp, grind =] theorem tagOfGammaMap_repGammaMap (i : DInfBraceTag) :
    tagOfGammaMap (repGammaMap i) = i := by cases i <;> simp

/-- Equivalence of $\gamma$-maps on $D_\infty$ expressed via `dInfAut b t` coordinates. -/
theorem gammaMap_dInf_equiv_iff {γ₁ γ₂ : GammaMap (DihedralGroup 0)} :
    GammaMap.Equiv γ₁ γ₂ ↔ ∃ (b : ℤ) (t : ZMod 2), γ₁.conjAct (dInfAut b t) = γ₂ := by
  rw [GammaMap.equiv_iff]
  exact ⟨fun ⟨φ, h⟩ ↦ ⟨autP φ, autQ φ, by rwa [dInfAut_autP_autQ]⟩,
    fun ⟨b, t, h⟩ ↦ ⟨dInfAut b t, h⟩⟩

private theorem emod_two_sign_mul_sub_eq (k b : ℤ) (hb : Even b) (t : ZMod 2) (c : ℤ) :
    (zmod2Sign t * (k - b) - 2 * c) % 2 = k % 2 := by
  rw [even_iff_two_dvd] at hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp only [zmod2Sign_zero, zmod2Sign_one] <;>
    omega

private theorem emod_two_sign_mul_sub_ne (k b : ℤ) (hb : ¬Even b) (t : ZMod 2) (c : ℤ) :
    (zmod2Sign t * (k - b) - 2 * c) % 2 ≠ k % 2 := by
  rw [even_iff_two_dvd] at hb
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp only [zmod2Sign_zero, zmod2Sign_one] <;>
    omega

private theorem emod_two_sign_mul_sub_eq' (k b : ℤ) (hb : Even b) (t : ZMod 2) :
    zmod2Sign t * (k - b) % 2 = k % 2 := by
  simpa using emod_two_sign_mul_sub_eq k b hb t 0

private theorem emod_two_sign_mul_sub_ne' (k b : ℤ) (hb : ¬Even b) (t : ZMod 2) :
    zmod2Sign t * (k - b) % 2 ≠ k % 2 := by
  simpa using emod_two_sign_mul_sub_ne k b hb t 0

private theorem ite_emod_two_eq_same {α : Type*} (x y : α) {m k : ℤ} (h : m % 2 = k % 2) :
    (if m % 2 = 0 then x else y) = (if k % 2 = 0 then x else y) := by rw [h]

private theorem ite_emod_two_eq_swap {α : Type*} (x y : α) {m k : ℤ} (h : m % 2 ≠ k % 2) :
    (if m % 2 = 0 then y else x) = (if k % 2 = 0 then x else y) := by
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · exact absurd (hm.trans hk.symm) h
  · simp only [hm, hk, one_ne_zero, ↓reduceIte]
  · simp only [hm, hk, one_ne_zero, ↓reduceIte]
  · exact absurd (hm.trans hk.symm) h

/-- `tagOfGammaMap` is invariant under the conjugation action of $\mathrm{Aut}(D_\infty)$. -/
@[simp, grind =] theorem tagOfGammaMap_conjAct (γ : GammaMap (DihedralGroup 0))
    (φ : MulAut (DihedralGroup 0)) : tagOfGammaMap (γ.conjAct φ) = tagOfGammaMap γ := by
  rw [← dInfAut_autP_autQ φ, ← gammaOfParam_paramOfGamma γ]
  generalize autP φ = b, autQ φ = t, paramOfGamma γ = u
  cases u with
  | c1 => simp
  | c2 k =>
    simp only [gammaOfParam_c2, conjAct_dInfAut_gamma2, tagOfGammaMap_gamma2]
    refine ite_emod_two_eq_same _ _ ?_
    simpa [sub_neg_eq_add] using emod_two_sign_mul_sub_eq' k (-2 * b) ⟨-b, by ring⟩ t
  | c3 => simp
  | c4 k =>
    simp only [gammaOfParam_c4, conjAct_dInfAut_gamma4, tagOfGammaMap_gamma4]
    exact ite_emod_two_eq_same _ _ (emod_two_sign_mul_sub_eq' k (2 * b) ⟨b, two_mul b⟩ t)
  | c5 k =>
    by_cases hb : Even b
    · rw [gammaOfParam_c5, conjAct_dInfAut_gamma5_of_even k hb t, tagOfGammaMap_gamma5,
        tagOfGammaMap_gamma5]
      exact ite_emod_two_eq_same _ _ (emod_two_sign_mul_sub_eq' k b hb t)
    · rw [gammaOfParam_c5, conjAct_dInfAut_gamma5_of_not_even k hb t, tagOfGammaMap_gamma7,
        tagOfGammaMap_gamma5]
      exact ite_emod_two_eq_swap _ _ (emod_two_sign_mul_sub_ne' k b hb t)
  | c6 k =>
    by_cases hb : Even b
    · rw [gammaOfParam_c6, conjAct_dInfAut_gamma6_of_even k hb t, tagOfGammaMap_gamma6,
        tagOfGammaMap_gamma6]
      exact ite_emod_two_eq_same _ _ (emod_two_sign_mul_sub_eq k b hb t (zmod2ToInt t))
    · rw [gammaOfParam_c6, conjAct_dInfAut_gamma6_of_not_even k hb t, tagOfGammaMap_gamma8,
        tagOfGammaMap_gamma6]
      exact ite_emod_two_eq_swap _ _ (emod_two_sign_mul_sub_ne k b hb t (zmod2ToInt t))
  | c7 k =>
    by_cases hb : Even b
    · rw [gammaOfParam_c7, conjAct_dInfAut_gamma7_of_even k hb t, tagOfGammaMap_gamma7,
        tagOfGammaMap_gamma7]
      exact ite_emod_two_eq_same _ _ (emod_two_sign_mul_sub_eq' k b hb t)
    · rw [gammaOfParam_c7, conjAct_dInfAut_gamma7_of_not_even k hb t, tagOfGammaMap_gamma5,
        tagOfGammaMap_gamma7]
      exact ite_emod_two_eq_swap _ _ (emod_two_sign_mul_sub_ne' k b hb t)
  | c8 k =>
    by_cases hb : Even b
    · rw [gammaOfParam_c8, conjAct_dInfAut_gamma8_of_even k hb t, tagOfGammaMap_gamma8,
        tagOfGammaMap_gamma8]
      exact ite_emod_two_eq_same _ _ (emod_two_sign_mul_sub_eq k b hb t (zmod2ToInt t))
    · rw [gammaOfParam_c8, conjAct_dInfAut_gamma8_of_not_even k hb t, tagOfGammaMap_gamma6,
        tagOfGammaMap_gamma8]
      exact ite_emod_two_eq_swap _ _ (emod_two_sign_mul_sub_ne k b hb t (zmod2ToInt t))

/-- Equivalent $\gamma$-maps on $D_\infty$ have the same `DInfBraceTag`. -/
theorem tagOfGammaMap_eq_of_equiv {γ₁ γ₂ : GammaMap (DihedralGroup 0)}
    (h : GammaMap.Equiv γ₁ γ₂) : tagOfGammaMap γ₁ = tagOfGammaMap γ₂ := by
  obtain ⟨φ, rfl⟩ := h; exact (tagOfGammaMap_conjAct γ₁ φ).symm

/-! ### 4. Orbit Claims and Representative Classification -/

/-- The equivalence class of $\gamma_{(1)}$ is the singleton $\{\gamma_{(1)}\}$. -/
theorem gammaMap_equiv_gamma1_iff {γ : GammaMap (DihedralGroup 0)} :
    GammaMap.Equiv gamma1 γ ↔ γ = gamma1 := by
  rw [gammaMap_dInf_equiv_iff]
  exact ⟨fun ⟨b, t, h⟩ ↦ h.symm.trans (conjAct_dInfAut_gamma1 b t), fun h ↦ ⟨0, 0, by simp [h]⟩⟩

/-- The equivalence class of $\gamma_{(3)}$ is the singleton $\{\gamma_{(3)}\}$. -/
theorem gammaMap_equiv_gamma3_iff {γ : GammaMap (DihedralGroup 0)} :
    GammaMap.Equiv gamma3 γ ↔ γ = gamma3 := by
  rw [gammaMap_dInf_equiv_iff]
  exact ⟨fun ⟨b, t, h⟩ ↦ h.symm.trans (conjAct_dInfAut_gamma3 b t), fun h ↦ ⟨0, 0, by simp [h]⟩⟩

private theorem false_of_ite_eq_ite {α : Type*} {p q : Prop} [Decidable p] [Decidable q]
    {x₁ x₂ y₁ y₂ : α} (heq : (if p then x₁ else x₂) = (if q then y₁ else y₂))
    (h11 : x₁ ≠ y₁) (h12 : x₁ ≠ y₂) (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) : False := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte] at heq
  · exact h11 heq
  · exact h12 heq
  · exact h21 heq
  · exact h22 heq

/-- No member of $\gamma_{(2, k)}$ is equivalent to any member of $\gamma_{(4, k')}$. -/
theorem not_equiv_gamma2_gamma4 (k k' : ℤ) : ¬GammaMap.Equiv (gamma2 k) (gamma4 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma2, tagOfGammaMap_gamma4] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

/-- No member of $\gamma_{(2, k)}$ is equivalent to any member of $\gamma_{(5, k')}$. -/
theorem not_equiv_gamma2_gamma5 (k k' : ℤ) : ¬GammaMap.Equiv (gamma2 k) (gamma5 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma2, tagOfGammaMap_gamma5] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

/-- No member of $\gamma_{(2, k)}$ is equivalent to any member of $\gamma_{(6, k')}$. -/
theorem not_equiv_gamma2_gamma6 (k k' : ℤ) : ¬GammaMap.Equiv (gamma2 k) (gamma6 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma2, tagOfGammaMap_gamma6] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

/-- No member of $\gamma_{(4, k)}$ is equivalent to any member of $\gamma_{(5, k')}$. -/
theorem not_equiv_gamma4_gamma5 (k k' : ℤ) : ¬GammaMap.Equiv (gamma4 k) (gamma5 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma4, tagOfGammaMap_gamma5] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

/-- No member of $\gamma_{(4, k)}$ is equivalent to any member of $\gamma_{(6, k')}$. -/
theorem not_equiv_gamma4_gamma6 (k k' : ℤ) : ¬GammaMap.Equiv (gamma4 k) (gamma6 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma4, tagOfGammaMap_gamma6] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

/-- No member of $\gamma_{(5, k)}$ is equivalent to any member of $\gamma_{(6, k')}$. -/
theorem not_equiv_gamma5_gamma6 (k k' : ℤ) : ¬GammaMap.Equiv (gamma5 k) (gamma6 k') := fun h ↦
  false_of_ite_eq_ite
    (by simpa [tagOfGammaMap_gamma5, tagOfGammaMap_gamma6] using tagOfGammaMap_eq_of_equiv h)
    (by decide) (by decide) (by decide) (by decide)

private theorem modEq_two_of_ite_eq {α : Type*} {x y : α} {k k' : ℤ}
    (h : (if k % 2 = 0 then x else y) = (if k' % 2 = 0 then x else y)) (hne : x ≠ y) :
    k ≡ k' [ZMOD 2] := by
  change k % 2 = k' % 2
  rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
    rcases Int.emod_two_eq_zero_or_one k' with hk' | hk'
  · rw [hk, hk']
  · simp only [hk, hk', one_ne_zero, ↓reduceIte] at h; exact absurd h hne
  · simp only [hk, hk', one_ne_zero, ↓reduceIte] at h; exact absurd h.symm hne
  · rw [hk, hk']

private theorem even_sub_of_modEq_two {k k' : ℤ} (h : k ≡ k' [ZMOD 2]) : Even (k - k') := by
  have hm : k % 2 = k' % 2 := h; rw [even_iff_two_dvd]; omega

/-- Within family $\gamma_{(2, k)}$, $\gamma_{(2, k)} \sim \gamma_{(2, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma2_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma2 k) (gamma2 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma2] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  have hm : k % 2 = k' % 2 := h
  refine gammaMap_dInf_equiv_iff.mpr ⟨(k' - k) / 2, 0, ?_⟩
  rw [conjAct_dInfAut_gamma2, zmod2Sign_zero, one_mul]; exact congrArg gamma2 (by omega)

/-- Within family $\gamma_{(4, k)}$, $\gamma_{(4, k)} \sim \gamma_{(4, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma4_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma4 k) (gamma4 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma4] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  have hm : k % 2 = k' % 2 := h
  refine gammaMap_dInf_equiv_iff.mpr ⟨(k - k') / 2, 0, ?_⟩
  rw [conjAct_dInfAut_gamma4, zmod2Sign_zero, one_mul]; exact congrArg gamma4 (by omega)

/-- Within family $\gamma_{(5, k)}$, $\gamma_{(5, k)} \sim \gamma_{(5, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma5_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma5 k) (gamma5 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma5] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  refine gammaMap_dInf_equiv_iff.mpr ⟨k - k', 0, ?_⟩
  rw [conjAct_dInfAut_gamma5_of_even k (even_sub_of_modEq_two h) 0, zmod2Sign_zero, one_mul,
    sub_sub_cancel]

/-- Within family $\gamma_{(6, k)}$, $\gamma_{(6, k)} \sim \gamma_{(6, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma6_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma6 k) (gamma6 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma6] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  exact gammaMap_dInf_equiv_iff.mpr ⟨k - k', 0, by
    rw [conjAct_dInfAut_gamma6_zero_of_even k (even_sub_of_modEq_two h), sub_sub_cancel]⟩

/-- Within family $\gamma_{(7, k)}$, $\gamma_{(7, k)} \sim \gamma_{(7, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma7_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma7 k) (gamma7 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma7] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  refine gammaMap_dInf_equiv_iff.mpr ⟨k - k', 0, ?_⟩
  rw [conjAct_dInfAut_gamma7_of_even k (even_sub_of_modEq_two h) 0, zmod2Sign_zero, one_mul,
    sub_sub_cancel]

/-- Within family $\gamma_{(8, k)}$, $\gamma_{(8, k)} \sim \gamma_{(8, k')}$ iff
$k \equiv k' \pmod{2}$. -/
theorem gamma8_equiv_iff (k k' : ℤ) :
    GammaMap.Equiv (gamma8 k) (gamma8 k') ↔ k ≡ k' [ZMOD 2] := by
  refine ⟨fun h ↦ modEq_two_of_ite_eq
    (by simpa [tagOfGammaMap_gamma8] using tagOfGammaMap_eq_of_equiv h) (by decide), fun h ↦ ?_⟩
  exact gammaMap_dInf_equiv_iff.mpr ⟨k - k', 0, by
    rw [conjAct_dInfAut_gamma8_zero_of_even k (even_sub_of_modEq_two h), sub_sub_cancel]⟩

/-- Cross-family equivalence $\gamma_{(5, 0)} \sim \gamma_{(7, 1)}$. -/
theorem equiv_gamma5_zero_gamma7_one : GammaMap.Equiv (gamma5 0) (gamma7 1) :=
  ⟨dInfAut (-1) 0, by
    simpa using conjAct_dInfAut_gamma5_of_not_even 0 (by decide : ¬Even (-1 : ℤ)) 0⟩

/-- Cross-family equivalence $\gamma_{(5, 1)} \sim \gamma_{(7, 0)}$. -/
theorem equiv_gamma5_one_gamma7_zero : GammaMap.Equiv (gamma5 1) (gamma7 0) :=
  ⟨dInfAut 1 0, by
    simpa using conjAct_dInfAut_gamma5_of_not_even 1 (by decide : ¬Even (1 : ℤ)) 0⟩

/-- Cross-family equivalence $\gamma_{(6, 0)} \sim \gamma_{(8, 1)}$. -/
theorem equiv_gamma6_zero_gamma8_one : GammaMap.Equiv (gamma6 0) (gamma8 1) :=
  ⟨dInfAut (-1) 0, by
    simpa using conjAct_dInfAut_gamma6_zero_of_not_even 0 (by decide : ¬Even (-1 : ℤ))⟩

/-- Cross-family equivalence $\gamma_{(6, 1)} \sim \gamma_{(8, 0)}$. -/
theorem equiv_gamma6_one_gamma8_zero : GammaMap.Equiv (gamma6 1) (gamma8 0) :=
  ⟨dInfAut 1 0, by
    simpa using conjAct_dInfAut_gamma6_zero_of_not_even 1 (by decide : ¬Even (1 : ℤ))⟩

/-- Every $\gamma$-map $\gamma$ on $D_\infty$ is equivalent to `repGammaMap (tagOfGammaMap γ)`. -/
theorem equiv_repGammaMap_tagOfGammaMap (γ : GammaMap (DihedralGroup 0)) :
    GammaMap.Equiv γ (repGammaMap (tagOfGammaMap γ)) := by
  rw [← gammaOfParam_paramOfGamma γ, tagOfGammaMap_gammaOfParam]
  generalize paramOfGamma γ = u
  cases u with
  | c1 => exact GammaMap.equiv_refl gamma1
  | c2 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using (gamma2_equiv_iff k 0).mpr hk
    · simpa [hk] using (gamma2_equiv_iff k 1).mpr hk
  | c3 => exact GammaMap.equiv_refl gamma3
  | c4 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using (gamma4_equiv_iff k 0).mpr hk
    · simpa [hk] using (gamma4_equiv_iff k 1).mpr hk
  | c5 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using (gamma5_equiv_iff k 0).mpr hk
    · simpa [hk] using (gamma5_equiv_iff k 1).mpr hk
  | c6 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using (gamma6_equiv_iff k 0).mpr hk
    · simpa [hk] using (gamma6_equiv_iff k 1).mpr hk
  | c7 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using GammaMap.equiv_trans ((gamma7_equiv_iff k 0).mpr hk)
        (GammaMap.equiv_symm equiv_gamma5_one_gamma7_zero)
    · simpa [hk] using GammaMap.equiv_trans ((gamma7_equiv_iff k 1).mpr hk)
        (GammaMap.equiv_symm equiv_gamma5_zero_gamma7_one)
  | c8 k =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using GammaMap.equiv_trans ((gamma8_equiv_iff k 0).mpr hk)
        (GammaMap.equiv_symm equiv_gamma6_one_gamma8_zero)
    · simpa [hk] using GammaMap.equiv_trans ((gamma8_equiv_iff k 1).mpr hk)
        (GammaMap.equiv_symm equiv_gamma6_zero_gamma8_one)

/-- Two $\gamma$-maps on $D_\infty$ are equivalent if and only if they have the same
`DInfBraceTag`. -/
theorem gammaMap_equiv_iff_tagOfGammaMap_eq {γ₁ γ₂ : GammaMap (DihedralGroup 0)} :
    GammaMap.Equiv γ₁ γ₂ ↔ tagOfGammaMap γ₁ = tagOfGammaMap γ₂ :=
  ⟨tagOfGammaMap_eq_of_equiv, fun h ↦
    GammaMap.equiv_trans (equiv_repGammaMap_tagOfGammaMap γ₁)
      (h ▸ GammaMap.equiv_symm (equiv_repGammaMap_tagOfGammaMap γ₂))⟩

/-- `tagOfGammaMap γ = i` holds if and only if $\gamma$ is equivalent to `repGammaMap i`. -/
theorem tagOfGammaMap_eq_iff {γ : GammaMap (DihedralGroup 0)} {i : DInfBraceTag} :
    tagOfGammaMap γ = i ↔ GammaMap.Equiv γ (repGammaMap i) := by
  rw [gammaMap_equiv_iff_tagOfGammaMap_eq, tagOfGammaMap_repGammaMap]

/-- Pairwise non-equivalence of the ten canonical representatives: `repGammaMap i` and
`repGammaMap j` are equivalent if and only if `i = j`. -/
@[simp, grind =] theorem repGammaMap_equiv_iff {i j : DInfBraceTag} :
    GammaMap.Equiv (repGammaMap i) (repGammaMap j) ↔ i = j := by
  rw [gammaMap_equiv_iff_tagOfGammaMap_eq, tagOfGammaMap_repGammaMap, tagOfGammaMap_repGammaMap]

/-- Injectivity of `repGammaMap : DInfBraceTag → GammaMap (DihedralGroup 0)`. -/
theorem repGammaMap_injective : Function.Injective repGammaMap :=
  Function.LeftInverse.injective tagOfGammaMap_repGammaMap

@[simp, grind =] theorem repGammaMap_inj {i j : DInfBraceTag} :
    repGammaMap i = repGammaMap j ↔ i = j :=
  repGammaMap_injective.eq_iff

/-- Every $\gamma$-map on $D_\infty$ is equivalent to a unique representative among the ten
elements `repGammaMap i` (`i : DInfBraceTag`). -/
theorem existsUnique_dInfBraceTag_equiv (γ : GammaMap (DihedralGroup 0)) :
    ∃! i : DInfBraceTag, GammaMap.Equiv γ (repGammaMap i) :=
  ⟨tagOfGammaMap γ, equiv_repGammaMap_tagOfGammaMap γ,
    fun _ hj ↦ (tagOfGammaMap_eq_iff.mpr hj).symm⟩

/-- Computable bijection from the quotient `GammaMapEquivClass (DihedralGroup 0)` of
$\mathrm{Aut}(D_\infty)$-equivalence classes of $\gamma$-maps on $D_\infty$ to the ten-element
index type `DInfBraceTag`, with inverse `i ↦ GammaMapEquivClass.mk (repGammaMap i)`. -/
def gammaMapEquivClassEquivTag : GammaMapEquivClass (DihedralGroup 0) ≃ DInfBraceTag where
  toFun := Quotient.lift tagOfGammaMap (fun _ _ h ↦ tagOfGammaMap_eq_of_equiv h)
  invFun i := GammaMapEquivClass.mk (repGammaMap i)
  left_inv c := by
    induction c using Quotient.inductionOn with | h γ =>
    exact GammaMapEquivClass.mk_eq_iff.mpr (GammaMap.equiv_symm (equiv_repGammaMap_tagOfGammaMap γ))
  right_inv i := tagOfGammaMap_repGammaMap i

@[simp, grind =] theorem gammaMapEquivClassEquivTag_mk (γ : GammaMap (DihedralGroup 0)) :
    gammaMapEquivClassEquivTag (GammaMapEquivClass.mk γ) = tagOfGammaMap γ := rfl

@[simp, grind =] theorem gammaMapEquivClassEquivTag_symm_apply (i : DInfBraceTag) :
    gammaMapEquivClassEquivTag.symm i = GammaMapEquivClass.mk (repGammaMap i) := rfl

/-- Computable bijection from `DInfBraceTag` to `GammaMapEquivClass (DihedralGroup 0)` sending each
tag `i` to the equivalence class of `repGammaMap i`. -/
def tagEquivGammaMapEquivClass : DInfBraceTag ≃ GammaMapEquivClass (DihedralGroup 0) :=
  gammaMapEquivClassEquivTag.symm

@[simp, grind =] theorem tagEquivGammaMapEquivClass_apply (i : DInfBraceTag) :
    tagEquivGammaMapEquivClass i = GammaMapEquivClass.mk (repGammaMap i) := rfl

@[simp, grind =] theorem tagEquivGammaMapEquivClass_symm_mk (γ : GammaMap (DihedralGroup 0)) :
    tagEquivGammaMapEquivClass.symm (GammaMapEquivClass.mk γ) = tagOfGammaMap γ := rfl

/-- Finite enumeration of `GammaMapEquivClass (DihedralGroup 0)` transported from `DInfBraceTag`. -/
instance instFintypeGammaMapEquivClassDInf : Fintype (GammaMapEquivClass (DihedralGroup 0)) :=
  Fintype.ofEquiv DInfBraceTag tagEquivGammaMapEquivClass

/-- There are `Fintype.card = 10` equivalence classes of $\gamma$-maps on $D_\infty$. -/
@[simp, grind =] theorem card_gammaMapEquivClass_dInf :
    Fintype.card (GammaMapEquivClass (DihedralGroup 0)) = 10 :=
  Fintype.card_congr gammaMapEquivClassEquivTag

/-- There are `Nat.card = 10` equivalence classes of $\gamma$-maps on $D_\infty$. -/
theorem natCard_gammaMapEquivClass_dInf :
    Nat.card (GammaMapEquivClass (DihedralGroup 0)) = 10 := by
  rw [Nat.card_congr gammaMapEquivClassEquivTag, natCard_dInfBraceTag]

end Papers.arxiv_2606_29641

end
