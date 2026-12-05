module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21112.MainTheorem

/-!
# Euclidean Banach–Mazur Radius, Remark 3 (Gluskin Interpolation), and Non-Vacuity

This module formalizes:

* `banachMazurRadius_euclideanSpace`: $\mathscr{R}_{\mathrm{BM}}(\ell_2^n) = \sqrt{n}$ for every
  $n \in \mathbb{N}$ (combining John's theorem with the exact lower bound
  $d_{\mathrm{BM}}(\ell_2^n, \ell_\infty^n) \ge \sqrt{n}$ via Rademacher sign averaging),
* `remark_gluskin_interpolation`: the deterministic interpolation construction from **Remark 3**
  (`rem:gluskin`) of Friedland, Naor, and Youssef (`arXiv:2608.21112`), intersecting
  $B_{\mathbf{G}}$ with $\alpha \mathcal{E}$ for $1 \le \alpha \le \sqrt{n}$,
* `exists_joint_nonvacuity_witness`: a concrete non-degenerate ($n = 2$) joint witness verifying
  that all hypotheses of Lemma 2, Section 3, Theorem 1, the parallelepiped squeezing theorem, and
  Remark 3 are simultaneously inhabited.
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix
open Set

namespace Papers.arxiv_2608_21112

section EuclideanRadius

private def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

private theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private theorem sum_boolSign_mul_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε ↦ Function.update ε i (!ε i)
      invFun := fun ε ↦ Function.update ε i (!ε i)
      left_inv := fun ε ↦ by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ε ↦ by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have hflip : ∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j) =
      ∑ ε : Fin n → Bool, -(boolSign (ε i) * boolSign (ε j)) := by
    calc ∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)
        = ∑ ε : Fin n → Bool, boolSign ((flip ε) i) * boolSign ((flip ε) j) :=
          (Equiv.sum_comp flip fun ε ↦ boolSign (ε i) * boolSign (ε j)).symm
      _ = ∑ ε : Fin n → Bool, -(boolSign (ε i) * boolSign (ε j)) := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          have hji : j ≠ i := Ne.symm hij
          have h1 : boolSign ((flip ε) i) = -boolSign (ε i) := by
            simp only [flip, Equiv.coe_fn_mk, Function.update_self]
            cases ε i <;> simp [boolSign]
          have h2 : boolSign ((flip ε) j) = boolSign (ε j) := by
            simp [flip, hji]
          rw [h1, h2, neg_mul]
  rw [Finset.sum_neg_distrib] at hflip
  linarith

/-- Exact lower bound $d_{\mathrm{BM}}(\ell_2^n, \ell_\infty^n) \ge \sqrt{n}$ proved by averaging
$\|S \varepsilon\|_2^2$ over all sign vectors $\varepsilon \in \{\pm 1\}^n$. -/
theorem sqrt_le_banachMazurDist_euclideanSpace_piLp_top (n : ℕ) :
    Real.sqrt (n : ℝ) ≤
      TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [TauCeti.banachMazurDist_nonneg]
  · have hne : Nonempty (EuclideanSpace ℝ (Fin n) ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
      ⟨PiLp.idCLE ℝ (Fin n) 2 ⊤⟩
    rw [TauCeti.le_banachMazurDist_iff]
    intro T
    let S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := T.symm
    let u : (Fin n → Bool) → PiLp ⊤ (fun _ : Fin n ↦ ℝ) :=
      fun ε ↦ WithLp.toLp ⊤ (fun i ↦ boolSign (ε i))
    have hu_norm : ∀ ε : Fin n → Bool, ‖u ε‖ ≤ 1 := by
      intro ε
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) zero_le_one
      change |boolSign (ε i)| ≤ 1
      cases ε i <;> simp [boolSign]
    have hupper : ∑ ε : Fin n → Bool, ‖S (u ε)‖ ^ 2 ≤ ((2 : ℝ) ^ n) * ‖S‖ ^ 2 := by
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      calc ∑ ε : Fin n → Bool, ‖S (u ε)‖ ^ 2
          ≤ ∑ _ε : Fin n → Bool, ‖S‖ ^ 2 := by
              refine Finset.sum_le_sum fun ε _ ↦ ?_
              have h1 : ‖S (u ε)‖ ≤ ‖S‖ :=
                (ContinuousLinearMap.le_opNorm S (u ε)).trans
                  (mul_le_of_le_one_right (norm_nonneg S) (hu_norm ε))
              exact sq_le_sq' (by linarith [norm_nonneg (S (u ε)), norm_nonneg S]) h1
        _ = (Fintype.card (Fin n → Bool) : ℝ) * ‖S‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ n) * ‖S‖ ^ 2 := by rw [hcard]
    have hexpand : ∑ ε : Fin n → Bool, ‖S (u ε)‖ ^ 2 =
        ((2 : ℝ) ^ n) * ∑ i : Fin n, ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 := by
      have hterm : ∀ ε : Fin n → Bool,
          ‖S (u ε)‖ ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n,
              (boolSign (ε i) * boolSign (ε j)) *
                ⟪S (PiLp.single ⊤ i (1 : ℝ)), S (PiLp.single ⊤ j (1 : ℝ))⟫ := by
        intro ε
        have hu_sum : u ε = ∑ i : Fin n, boolSign (ε i) • PiLp.single ⊤ i (1 : ℝ) := by
          ext j
          simp [u, Pi.single_apply]
        rw [hu_sum, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∀ i : Fin n,
          ∑ ε : Fin n → Bool, ∑ j : Fin n,
              (boolSign (ε i) * boolSign (ε j)) *
                ⟪S (PiLp.single ⊤ i (1 : ℝ)), S (PiLp.single ⊤ j (1 : ℝ))⟫ =
            ∑ j : Fin n, (∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) *
              ⟪S (PiLp.single ⊤ i (1 : ℝ)), S (PiLp.single ⊤ j (1 : ℝ))⟫ := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      simp_rw [hswap]
      have hdiag : ∀ i : Fin n,
          ∑ j : Fin n, (∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε j)) *
              ⟪S (PiLp.single ⊤ i (1 : ℝ)), S (PiLp.single ⊤ j (1 : ℝ))⟫ =
            ((2 : ℝ) ^ n) * ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · have hcard : ∑ ε : Fin n → Bool, boolSign (ε i) * boolSign (ε i) = (2 : ℝ) ^ n := by
            simp_rw [boolSign_mul_self]
            simp [Fintype.card_bool, Fintype.card_fin]
          rw [hcard, real_inner_self_eq_norm_sq]
        · intro j _ hji
          rw [sum_boolSign_mul_eq_zero (Ne.symm hji), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiag, ← Finset.mul_sum]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsum_le : ∑ i : Fin n, ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 ≤ ‖S‖ ^ 2 := by
      have hmul : ((2 : ℝ) ^ n) * ∑ i : Fin n, ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 ≤
          ((2 : ℝ) ^ n) * ‖S‖ ^ 2 := hexpand ▸ hupper
      exact le_of_mul_le_mul_left hmul h2pos
    have hlower : (n : ℝ) ≤ ‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ ^ 2 *
        ∑ i : Fin n, ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n,
              ‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ ^ 2 *
                ‖S (PiLp.single ⊤ i (1 : ℝ))‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let ei : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := PiLp.single ⊤ i (1 : ℝ)
            have hone : (1 : ℝ) ≤ ‖ei‖ := by
              have h1 : |ei i| ≤ ‖ei‖ := PiLp.norm_apply_le ei i
              have h2 : |ei i| = 1 := by simp [ei]
              linarith
            have hT : ‖ei‖ ≤
                ‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖S ei‖ := by
              have hTS : T (S ei) = ei := T.apply_symm_apply ei
              calc ‖ei‖ = ‖T (S ei)‖ := by rw [hTS]
                _ ≤ _ := ContinuousLinearMap.le_opNorm
                    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (S ei)
            have hle : (1 : ℝ) ≤
                ‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖S ei‖ :=
              hone.trans hT
            have hsq := sq_le_sq' (by linarith [mul_nonneg (norm_nonneg (T :
              EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))) (norm_nonneg (S ei))])
              hle
            simpa [ei, mul_pow] using hsq
    have hsq_final : (n : ℝ) ≤
        (‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖S‖) ^ 2 := by
      rw [mul_pow]
      exact hlower.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
    calc Real.sqrt (n : ℝ)
        ≤ Real.sqrt ((‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ *
            ‖S‖) ^ 2) := Real.sqrt_le_sqrt hsq_final
      _ = ‖(T : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖S‖ :=
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact value of the Euclidean Banach–Mazur radius:
$\mathscr{R}_{\mathrm{BM}}(\ell_2^n) = \sqrt{n}$ for every $n \in \mathbb{N}$. -/
theorem banachMazurRadius_euclideanSpace (n : ℕ) :
    banachMazurRadius (EuclideanSpace ℝ (Fin n)) = Real.sqrt (n : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine banachMazurRadius_le fun X _ _ ⟨T⟩ ↦ ?_
    have : FiniteDimensional ℝ X := T.symm.toLinearEquiv.finiteDimensional
    have hdim : Module.finrank ℝ X = n := by
      rw [T.toLinearEquiv.finrank_eq]
      simp
    rw [TauCeti.banachMazurDist_comm, ← hdim]
    exact TauCeti.banachMazurDist_euclideanSpace_le_sqrt_finrank
  · exact (sqrt_le_banachMazurDist_euclideanSpace_piLp_top n).trans
      (banachMazurDist_le_banachMazurRadius ⟨PiLp.idCLE ℝ (Fin n) ⊤ 2⟩)

end EuclideanRadius

section GluskinRemark

universe u

private structure InterpSpace (G : Type u) where
  val : G

/-- **Remark 3** (`rem:gluskin`) of Friedland, Naor, and Youssef (`arXiv:2608.21112`):
given any $n$-dimensional real normed spaces $\mathbf{G}, \mathbf{G}'$ ($n \ge 1$) and
$1 \le \alpha \le \sqrt{n}$, intersecting $B_{\mathbf{G}}$ with $\alpha \mathcal{E}$ (where
$\mathcal{E} \subseteq B_{\mathbf{G}} \subseteq d_{\mathrm{BM}}(\ell_2^n, \mathbf{G}) \mathcal{E}$
is an extremal ellipsoid) produces an $n$-dimensional real normed space $\mathbf{G}_\alpha$
satisfying every inequality in Remark 3:
* $d_{\mathrm{BM}}(\ell_2^n, \mathbf{G}_\alpha) \le \alpha$,
* $d_{\mathrm{BM}}(\mathbf{G}_\alpha, \mathbf{G}) \le
  \max\{d_{\mathrm{BM}}(\ell_2^n, \mathbf{G})/\alpha, 1\} \le \sqrt{n}/\alpha$,
* $\frac{\alpha}{\sqrt{n}}\, d_{\mathrm{BM}}(\mathbf{G}', \mathbf{G}) \le
  d_{\mathrm{BM}}(\mathbf{G}', \mathbf{G}_\alpha) \le \mathscr{R}_{\mathrm{BM}}(\mathbf{G}_\alpha)
  \le d_{\mathrm{BM}}(\ell_2^n, \mathbf{G}_\alpha) \mathscr{R}_{\mathrm{BM}}(\ell_2^n) \le
  \alpha \sqrt{n}$. -/
theorem remark_gluskin_interpolation {n : ℕ} (hn : 0 < n)
    (G G' : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (hG : Nonempty (G ≃L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hG' : Nonempty (G' ≃L[ℝ] EuclideanSpace ℝ (Fin n)))
    {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ Real.sqrt (n : ℝ)) :
    ∃ (Gα : Type u) (_ : NormedAddCommGroup Gα) (_ : NormedSpace ℝ Gα),
      Nonempty (Gα ≃L[ℝ] G) ∧
      TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) Gα ≤ α ∧
      TauCeti.banachMazurDist ℝ Gα G ≤
        max (TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) G / α) 1 ∧
      TauCeti.banachMazurDist ℝ Gα G ≤ Real.sqrt (n : ℝ) / α ∧
      banachMazurRadius Gα ≤
        TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) Gα *
          banachMazurRadius (EuclideanSpace ℝ (Fin n)) ∧
      banachMazurRadius Gα ≤ α * Real.sqrt (n : ℝ) ∧
      TauCeti.banachMazurDist ℝ G' G / TauCeti.banachMazurDist ℝ Gα G ≤
        TauCeti.banachMazurDist ℝ G' Gα ∧
      (α / Real.sqrt (n : ℝ)) * TauCeti.banachMazurDist ℝ G' G ≤ banachMazurRadius Gα := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  obtain ⟨eG⟩ := hG
  obtain ⟨eG'⟩ := hG'
  have hfinG : FiniteDimensional ℝ G := eG.symm.toLinearEquiv.finiteDimensional
  have hfinG' : FiniteDimensional ℝ G' := eG'.symm.toLinearEquiv.finiteDimensional
  have hdimG : Module.finrank ℝ G = n := by rw [eG.toLinearEquiv.finrank_eq]; simp
  have hjohn : TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) G ≤ Real.sqrt (n : ℝ) := by
    rw [TauCeti.banachMazurDist_comm, ← hdimG]
    exact TauCeti.banachMazurDist_euclideanSpace_le_sqrt_finrank
  -- Obtain extremal ellipsoid isomorphism U : ℓ₂^n ≃L[ℝ] G with ‖U‖ = 1 and ‖U⁻¹‖ = d(ℓ₂^n, G).
  obtain ⟨U₀, hU₀_eq⟩ := TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := G) ⟨eG.symm⟩
  have hU₀_pos : 0 < ‖(U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] G)‖ := by
    let i0 : Fin n := ⟨0, hn⟩
    let v0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
    have hv0 : v0 ≠ 0 := by
      intro h0
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i0) h0
      simp [v0] at this
    have hUv0 : U₀ v0 ≠ 0 := fun h ↦ hv0 (U₀.injective (h.trans (map_zero U₀).symm))
    have h1 : ‖U₀ v0‖ ≤ ‖(U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] G)‖ * ‖v0‖ :=
      ContinuousLinearMap.le_opNorm (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] G) v0
    have hpos1 : 0 < ‖U₀ v0‖ := norm_pos_iff.2 hUv0
    have hpos2 : 0 < ‖v0‖ := norm_pos_iff.2 hv0
    nlinarith
  let r : ℝ := ‖(U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] G)‖
  have hr_ne : r ≠ 0 := hU₀_pos.ne'
  let U : EuclideanSpace ℝ (Fin n) ≃L[ℝ] G :=
    { toLinearEquiv :=
        { toFun := fun v ↦ r⁻¹ • U₀ v
          invFun := fun y ↦ r • U₀.symm y
          left_inv := fun v ↦ by
            dsimp only
            rw [map_smul, U₀.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          right_inv := fun y ↦ by
            dsimp only
            rw [map_smul, U₀.apply_symm_apply, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
          map_add' := fun u v ↦ by rw [map_add, smul_add]
          map_smul' := fun c v ↦ by rw [map_smul, smul_comm]; rfl }
      continuous_toFun := U₀.continuous.const_smul r⁻¹
      continuous_invFun := U₀.symm.continuous.const_smul r }
  let d : ℝ := TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) G
  have hU_le : ∀ v : EuclideanSpace ℝ (Fin n), ‖U v‖ ≤ ‖v‖ := by
    intro v
    change ‖r⁻¹ • U₀ v‖ ≤ ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hU₀_pos)]
    have hle := ContinuousLinearMap.le_opNorm (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] G) v
    calc r⁻¹ * ‖U₀ v‖ ≤ r⁻¹ * (r * ‖v‖) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.2 hU₀_pos).le
      _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hUsymm_le : ∀ y : G, ‖U.symm y‖ ≤ d * ‖y‖ := by
    intro y
    change ‖r • U₀.symm y‖ ≤ d * ‖y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hU₀_pos]
    have hle := ContinuousLinearMap.le_opNorm (U₀.symm : G →L[ℝ] EuclideanSpace ℝ (Fin n)) y
    calc r * ‖U₀.symm y‖
        ≤ r * (‖(U₀.symm : G →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hle hU₀_pos.le
      _ = (r * ‖(U₀.symm : G →L[ℝ] EuclideanSpace ℝ (Fin n))‖) * ‖y‖ := (mul_assoc _ _ _).symm
      _ = d * ‖y‖ := by rw [hU₀_eq]
  -- Construct Gα as InterpSpace G with norm max ‖y‖_G (α⁻¹ * ‖U⁻¹ y‖₂).
  let f : InterpSpace G ≃ G :=
    { toFun := InterpSpace.val
      invFun := InterpSpace.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let instAdd : AddCommGroup (InterpSpace G) := f.addCommGroup
  let fAdd : InterpSpace G ≃+ G := { toEquiv := f, map_add' := fun _ _ ↦ rfl }
  let instMod : Module ℝ (InterpSpace G) := AddEquiv.module ℝ fAdd
  let instNorm : Norm (InterpSpace G) := ⟨fun z ↦ max ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖)⟩
  let core : NormedSpace.Core ℝ (InterpSpace G) :=
    { norm_nonneg := fun z ↦ le_max_of_le_left (norm_nonneg z.val)
      norm_eq_zero_iff := fun z ↦ by
        change max ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖) = 0 ↔ z = 0
        constructor
        · intro hz
          have h1 : ‖z.val‖ ≤ 0 := le_trans (le_max_left _ _) hz.le
          have h2 : z.val = 0 := norm_le_zero_iff.1 h1
          cases z
          exact congrArg InterpSpace.mk h2
        · rintro rfl
          change max ‖(0 : G)‖ (α⁻¹ * ‖U.symm (0 : G)‖) = 0
          simp
      norm_smul := fun c z ↦ by
        change max ‖c • z.val‖ (α⁻¹ * ‖U.symm (c • z.val)‖) =
          ‖c‖ * max ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖)
        rw [map_smul, norm_smul, norm_smul, ← mul_left_comm,
          ← mul_max_of_nonneg _ _ (norm_nonneg c)]
      norm_triangle := fun a b ↦ by
        change max ‖a.val + b.val‖ (α⁻¹ * ‖U.symm (a.val + b.val)‖) ≤
          max ‖a.val‖ (α⁻¹ * ‖U.symm a.val‖) + max ‖b.val‖ (α⁻¹ * ‖U.symm b.val‖)
        rw [max_le_iff]
        constructor
        · exact (norm_add_le a.val b.val).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
        · rw [map_add]
          calc α⁻¹ * ‖U.symm a.val + U.symm b.val‖
              ≤ α⁻¹ * (‖U.symm a.val‖ + ‖U.symm b.val‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.2 hαpos).le
            _ = α⁻¹ * ‖U.symm a.val‖ + α⁻¹ * ‖U.symm b.val‖ := mul_add _ _ _
            _ ≤ max ‖a.val‖ (α⁻¹ * ‖U.symm a.val‖) + max ‖b.val‖ (α⁻¹ * ‖U.symm b.val‖) :=
                add_le_add (le_max_right _ _) (le_max_right _ _) }
  let instNG : NormedAddCommGroup (InterpSpace G) := NormedAddCommGroup.ofCore core
  let instNS : NormedSpace ℝ (InterpSpace G) := NormedSpace.ofCore core
  let idLin : InterpSpace G ≃ₗ[ℝ] G :=
    { toFun := InterpSpace.val
      invFun := InterpSpace.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfinGα : FiniteDimensional ℝ (InterpSpace G) := idLin.symm.finiteDimensional
  let idCLE : InterpSpace G ≃L[ℝ] G := idLin.toContinuousLinearEquiv
  let Uα : EuclideanSpace ℝ (Fin n) ≃L[ℝ] InterpSpace G := U.trans idCLE.symm
  -- 1. d_BM(ℓ₂^n, Gα) ≤ α.
  have hUα_norm : ‖(Uα : EuclideanSpace ℝ (Fin n) →L[ℝ] InterpSpace G)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    change max ‖U v‖ (α⁻¹ * ‖U.symm (U v)‖) ≤ ‖v‖
    rw [U.symm_apply_apply, max_le_iff]
    refine ⟨hU_le v, ?_⟩
    have hinv : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα1
    calc α⁻¹ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hUα_symm : ‖(Uα.symm : InterpSpace G →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ α := by
    refine ContinuousLinearMap.opNorm_le_bound _ hαpos.le fun z ↦ ?_
    change ‖U.symm z.val‖ ≤ α * max ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖)
    calc ‖U.symm z.val‖ = α * (α⁻¹ * ‖U.symm z.val‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul]
      _ ≤ α * max ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le
  have hd_l2 : TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) ≤ α := by
    calc TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G)
        ≤ ‖(Uα : EuclideanSpace ℝ (Fin n) →L[ℝ] InterpSpace G)‖ *
            ‖(Uα.symm : InterpSpace G →L[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
          TauCeti.banachMazurDist_le Uα
      _ ≤ 1 * α := mul_le_mul hUα_norm hUα_symm (norm_nonneg _) zero_le_one
      _ = α := one_mul α
  -- 2. d_BM(Gα, G) ≤ max (d / α) 1 ≤ √n / α.
  have hid_norm : ‖(idCLE : InterpSpace G →L[ℝ] G)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    exact le_max_left ‖z.val‖ (α⁻¹ * ‖U.symm z.val‖)
  have hid_symm : ‖(idCLE.symm : G →L[ℝ] InterpSpace G)‖ ≤ max (d / α) 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right zero_le_one) fun y ↦ ?_
    change max ‖y‖ (α⁻¹ * ‖U.symm y‖) ≤ max (d / α) 1 * ‖y‖
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · calc ‖y‖ = 1 * ‖y‖ := (one_mul _).symm
        _ ≤ max (d / α) 1 * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)
    · calc α⁻¹ * ‖U.symm y‖ ≤ α⁻¹ * (d * ‖y‖) :=
            mul_le_mul_of_nonneg_left (hUsymm_le y) (inv_pos.2 hαpos).le
        _ = (d / α) * ‖y‖ := by ring
        _ ≤ max (d / α) 1 * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)
  have hd_G_max : TauCeti.banachMazurDist ℝ (InterpSpace G) G ≤ max (d / α) 1 := by
    calc TauCeti.banachMazurDist ℝ (InterpSpace G) G
        ≤ ‖(idCLE : InterpSpace G →L[ℝ] G)‖ * ‖(idCLE.symm : G →L[ℝ] InterpSpace G)‖ :=
          TauCeti.banachMazurDist_le idCLE
      _ ≤ 1 * max (d / α) 1 := mul_le_mul hid_norm hid_symm (norm_nonneg _) zero_le_one
      _ = max (d / α) 1 := one_mul _
  have hd_G_sqrt : TauCeti.banachMazurDist ℝ (InterpSpace G) G ≤ Real.sqrt (n : ℝ) / α := by
    refine hd_G_max.trans (max_le ?_ ?_)
    · exact div_le_div_of_nonneg_right hjohn hαpos.le
    · exact (one_le_div hαpos).2 hα2
  -- 3. R_BM(Gα) ≤ d_BM(ℓ₂^n, Gα) * R_BM(ℓ₂^n) ≤ α * √n.
  have hrad_tri : banachMazurRadius (InterpSpace G) ≤
      TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) *
        banachMazurRadius (EuclideanSpace ℝ (Fin n)) := by
    refine banachMazurRadius_le fun Y _ _ hTY ↦ ?_
    obtain ⟨TY⟩ := hTY
    calc TauCeti.banachMazurDist ℝ (InterpSpace G) Y
        ≤ TauCeti.banachMazurDist ℝ (InterpSpace G) (EuclideanSpace ℝ (Fin n)) *
            TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) Y :=
          TauCeti.banachMazurDist_triangle ⟨Uα.symm⟩
      _ = TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) *
            TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) Y := by
          rw [TauCeti.banachMazurDist_comm]
      _ ≤ TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) *
            banachMazurRadius (EuclideanSpace ℝ (Fin n)) :=
          mul_le_mul_of_nonneg_left
            (banachMazurDist_le_banachMazurRadius ⟨TY.trans Uα.symm⟩)
            TauCeti.banachMazurDist_nonneg
  have hrad_upper : banachMazurRadius (InterpSpace G) ≤ α * Real.sqrt (n : ℝ) := by
    calc banachMazurRadius (InterpSpace G)
        ≤ TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) *
            banachMazurRadius (EuclideanSpace ℝ (Fin n)) := hrad_tri
      _ = TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin n)) (InterpSpace G) *
            Real.sqrt (n : ℝ) := by rw [banachMazurRadius_euclideanSpace]
      _ ≤ α * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hd_l2 (Real.sqrt_nonneg _)
  -- 4. Lower bound via triangle inequality with G'.
  have hGα_nt : Nontrivial (InterpSpace G) := by
    let i0 : Fin n := ⟨0, hn⟩
    have hv0 : EuclideanSpace.single i0 (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
      intro h0
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i0) h0
      simp at this
    exact ⟨⟨Uα (EuclideanSpace.single i0 (1 : ℝ)), 0,
      fun h ↦ hv0 (Uα.injective (h.trans (map_zero Uα).symm))⟩⟩
  have hd_G_pos : 0 < TauCeti.banachMazurDist ℝ (InterpSpace G) G :=
    lt_of_lt_of_le zero_lt_one (TauCeti.one_le_banachMazurDist ⟨idCLE⟩)
  have htri_G' : TauCeti.banachMazurDist ℝ G' G / TauCeti.banachMazurDist ℝ (InterpSpace G) G ≤
      TauCeti.banachMazurDist ℝ G' (InterpSpace G) := by
    rw [div_le_iff₀ hd_G_pos]
    have h := TauCeti.banachMazurDist_triangle (𝕜 := ℝ) (E := G') (F := InterpSpace G) (G := G)
      ⟨eG'.trans Uα⟩
    exact h
  have hrad_lower : (α / Real.sqrt (n : ℝ)) * TauCeti.banachMazurDist ℝ G' G ≤
      banachMazurRadius (InterpSpace G) := by
    have hdiv : (α / Real.sqrt (n : ℝ)) * TauCeti.banachMazurDist ℝ G' G ≤
        TauCeti.banachMazurDist ℝ G' G / TauCeti.banachMazurDist ℝ (InterpSpace G) G := by
      have h1 : TauCeti.banachMazurDist ℝ G' G / (Real.sqrt (n : ℝ) / α) =
          (α / Real.sqrt (n : ℝ)) * TauCeti.banachMazurDist ℝ G' G := by
        field_simp [hαpos.ne', hsqpos.ne']
      rw [← h1]
      exact div_le_div_of_nonneg_left TauCeti.banachMazurDist_nonneg hd_G_pos hd_G_sqrt
    calc (α / Real.sqrt (n : ℝ)) * TauCeti.banachMazurDist ℝ G' G
        ≤ TauCeti.banachMazurDist ℝ G' G / TauCeti.banachMazurDist ℝ (InterpSpace G) G := hdiv
      _ ≤ TauCeti.banachMazurDist ℝ G' (InterpSpace G) := htri_G'
      _ = TauCeti.banachMazurDist ℝ (InterpSpace G) G' := TauCeti.banachMazurDist_comm
      _ ≤ banachMazurRadius (InterpSpace G) :=
          banachMazurDist_le_banachMazurRadius ⟨eG'.trans Uα⟩
  exact ⟨InterpSpace G, instNG, instNS, ⟨idCLE⟩, hd_l2, hd_G_max, hd_G_sqrt, hrad_tri,
    hrad_upper, htri_G', hrad_lower⟩

end GluskinRemark

section NonVacuity

/-- Concrete non-degenerate ($n = 2$) joint non-vacuity witness showing that the hypotheses of
Lemma 2, Section 3's determinant maximizer, Theorem 1, the parallelepiped-approximation theorem,
and Remark 3 are all simultaneously inhabited on genuine intended-domain objects. -/
theorem exists_joint_nonvacuity_witness :
    let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    (0 < (2 : ℕ)) ∧
    Convex.IsCenteredSymmetricConvexBody (unitCube 2) ∧
    (∃ A ∈ feasibleSet e 1, A.PosDef ∧ IsMaxOn Matrix.det (feasibleSet e 1) A) ∧
    banachMazurRadius (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    banachMazurRadius (EuclideanSpace ℝ (Fin 2)) = Real.sqrt 2 ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  refine ⟨by norm_num, ?_, exists_det_maximizer_feasibleSet (by norm_num) e zero_lt_one,
    banachMazurRadius_piLp_top_le 2, banachMazurRadius_euclideanSpace 2, le_rfl, ?_⟩
  · have heq : unitCube 2 = Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
      ext x
      simp only [mem_unitCube_iff, Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]
    rw [heq]
    exact Convex.isCenteredSymmetricConvexBody_closedBall zero_lt_one
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)

end NonVacuity

end Papers.arxiv_2608_21112
