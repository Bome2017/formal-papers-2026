module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.BipartiteGenerators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bipartite Semidirect-Product Obstruction for $n \equiv m \equiv 2 \pmod 4$

This module formalizes the second half of Section 4 of `arXiv:2606.08215v1`, culminating in the
non-splitting theorem for the bipartite projective Clifford extension when $n \equiv m \equiv 2
\pmod 4$:
* Lemma 4.5 (`bipartite_phase_relations`): scalar phase identities induced by the generator
  relations;
* Proposition 4.6 (`bipartite_gamma_pow_action`, `bipartite_alpha_pow_action`): inductive formulas
  for $\Omega_{\gamma^t}$ and $\Omega_{\alpha^t}$;
* Lemma 4.7 (`bipartite_order_phase_relations`) and Lemma 4.8
  (`bipartite_simplified_phase_relations`): order constraints from $\gamma^{\gcd(n, m)} = 1$ and
  $\alpha^n = 1$;
* Lemma 4.9 (`bipartite_two_mod_four_phases`) and Proposition 4.10
  (`bipartite_two_mod_four_isEmpty_splitting`): non-existence of any right splitting
  $\Omega : \mathrm{Sp}_{[n, m]} \to^* \overline{\mathcal{C}}_{[n, m]}$ when
  $n \equiv m \equiv 2 \pmod 4$.

All results in this module are proved unconditionally under standard Lean axioms.

## Source correspondence

* `arXiv:2606.08215v1`, Section 4 (lines 809–1015): Lemma 4.5 (`\label{lemma 2.3}`),
  Proposition 4.6 (`\label{proposition 3.1}`), Lemma 4.7 (`\label{lemma 2.5}`), Lemma 4.8
  (`\label{lemma 3.4}`), Lemma 4.9 (`\label{lemma 4.1}`), and Proposition 4.10
  (`\label{composite_system_semidirect}`).
-/

public section

namespace Papers.arxiv_2606_08215

/-! ### Helper identities for bipartite Weyl operators and unitary phases -/

private lemma unitary_coe_inv (z : unitary ℂ) : (z⁻¹).1 = z.1⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one])

private lemma unitary_sq_eq_one_iff_pm {z : unitary ℂ} :
    z⁻¹ = z ↔ z.1 = 1 ∨ z.1 = -1 := by
  constructor
  · intro h
    have hmul : z.1 * z.1 = 1 := by
      calc
        z.1 * z.1 = z.1 * (z⁻¹).1 := by rw [h]
        _ = (z * z⁻¹).1 := rfl
        _ = 1 := by rw [mul_inv_cancel, OneMemClass.coe_one]
    have hfac : (z.1 - 1) * (z.1 + 1) = 0 := by
      calc
        (z.1 - 1) * (z.1 + 1) = z.1 * z.1 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hmul
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · intro h
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    rw [Submonoid.coe_mul, OneMemClass.coe_one]
    rcases h with h1 | h1 <;> simp [h1]

private lemma weylOp_comm_of_disjoint (d : Fin 2 → ℕ) [∀ i, NeZero (d i)]
    {a₁ b₁ a₂ b₂ : Fin 2 → ℤ} (h1 : ∀ i, a₂ i * b₁ i = 0) (h2 : ∀ i, a₁ i * b₂ i = 0) :
    weylOp d a₁ b₁ * weylOp d a₂ b₂ = weylOp d a₂ b₂ * weylOp d a₁ b₁ := by
  rw [weylOp_mul, weylOp_mul, add_comm a₁ a₂, add_comm b₁ b₂]
  have hp : ∀ f : Fin 2 → ℤ, (∀ i, f i = 0) →
      (⟨∏ i, (omega (d i)) ^ f i,
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) = 1 :=
    fun f hf ↦ Subtype.ext (by simp [hf])
  rw [hp _ h1, hp _ h2]

private lemma genP1_comm_genP2 (n m : ℕ) [NeZero n] [NeZero m] :
    Commute (genP1 n m) (genP2 n m) := by
  rw [Commute, SemiconjBy, genP1_def, genP2_def]
  exact weylOp_comm_of_disjoint _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

private lemma genP1_comm_genQ2 (n m : ℕ) [NeZero n] [NeZero m] :
    Commute (genP1 n m) (genQ2 n m) := by
  rw [Commute, SemiconjBy, genP1_def, genQ2_def]
  exact weylOp_comm_of_disjoint _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

private lemma genQ1_comm_genP2 (n m : ℕ) [NeZero n] [NeZero m] :
    Commute (genQ1 n m) (genP2 n m) := by
  rw [Commute, SemiconjBy, genQ1_def, genP2_def]
  exact weylOp_comm_of_disjoint _ (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

private lemma genP1_inv_mul_genQ1_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genP1 n m)⁻¹ * (genQ1 n m)⁻¹ = weylOp ![n, m] ![-1, 0] ![-1, 0] := by
  rw [genP1_inv, genQ1_inv, weylOp_mul]
  have hp : (⟨∏ i : Fin 2, (omega (![n, m] i)) ^ ((![0, 0] : Fin 2 → ℤ) i * ![0, 0] i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [Fin.prod_univ_two])
  have ha : (![-1, 0] : Fin 2 → ℤ) + ![0, 0] = ![-1, 0] := by ext i; fin_cases i <;> simp
  have hb : (![0, 0] : Fin 2 → ℤ) + ![-1, 0] = ![-1, 0] := by ext i; fin_cases i <;> simp
  rw [hp, scalarUnit_one, one_mul, ha, hb]

private lemma genQ1_inv_mul_genP1_inv (n m : ℕ) [NeZero n] [NeZero m] :
    (genQ1 n m)⁻¹ * (genP1 n m)⁻¹ =
      scalarUnit (MultiIdx ![n, m]) ⟨omega n, omega_mem_unitary n⟩ *
        weylOp ![n, m] ![-1, 0] ![-1, 0] := by
  rw [genQ1_inv, genP1_inv, weylOp_mul]
  have hp : (⟨∏ i : Fin 2, (omega (![n, m] i)) ^ ((![-1, 0] : Fin 2 → ℤ) i * ![-1, 0] i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) =
      ⟨omega n, omega_mem_unitary n⟩ :=
    Subtype.ext (by simp [Fin.prod_univ_two])
  have ha : (![0, 0] : Fin 2 → ℤ) + ![-1, 0] = ![-1, 0] := by ext i; fin_cases i <;> simp
  have hb : (![-1, 0] : Fin 2 → ℤ) + ![0, 0] = ![-1, 0] := by ext i; fin_cases i <;> simp
  rw [hp, ha, hb]

private lemma genP1_mul_genQ1_mul_genP2_pow (n m t : ℕ) [NeZero n] [NeZero m] :
    (genP1 n m * genQ1 n m) * genP2 n m ^ t = weylOp ![n, m] ![1, (t : ℤ)] ![1, 0] := by
  rw [genP1_mul_genQ1, genP2_pow, weylOp_mul]
  have hp : (⟨∏ i : Fin 2, (omega (![n, m] i)) ^ ((![0, (t : ℤ)] : Fin 2 → ℤ) i * ![1, 0] i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [Fin.prod_univ_two])
  have ha : (![1, 0] : Fin 2 → ℤ) + ![0, (t : ℤ)] = ![1, (t : ℤ)] := by
    ext i; fin_cases i <;> simp
  have hb : (![1, 0] : Fin 2 → ℤ) + ![0, 0] = ![1, 0] := by ext i; fin_cases i <;> simp
  rw [hp, scalarUnit_one, one_mul, ha, hb]

private lemma genP1_pow_mul_genP2_mul_genQ2 (n m t : ℕ) [NeZero n] [NeZero m] :
    genP1 n m ^ t * (genP2 n m * genQ2 n m) = weylOp ![n, m] ![(t : ℤ), 1] ![0, 1] := by
  rw [genP1_pow, genP2_mul_genQ2, weylOp_mul]
  have hp : (⟨∏ i : Fin 2, (omega (![n, m] i)) ^ ((![0, 1] : Fin 2 → ℤ) i * ![0, 0] i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [Fin.prod_univ_two])
  have ha : (![(t : ℤ), 0] : Fin 2 → ℤ) + ![0, 1] = ![(t : ℤ), 1] := by
    ext i; fin_cases i <;> simp
  have hb : (![0, 0] : Fin 2 → ℤ) + ![0, 1] = ![0, 1] := by ext i; fin_cases i <;> simp
  rw [hp, scalarUnit_one, one_mul, ha, hb]

private lemma projClifford_apply_pow_fix {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) {U : Matrix.unitaryGroup (MultiIdx d) ℂ}
    (h : φ.1 U.1 = U.1) (t : ℕ) : φ.1 (U ^ t).1 = (U ^ t).1 := by
  simpa using projClifford_apply_pow_of_eq (z := 1) φ (by simpa using h) t

/-! ### Lemma 4.5: scalar phase relations -/

/-- Corrected Lemma 4.5 (`\label{lemma 2.3}`): phase relations forced by Proposition 4.2.
Because $Q_n P_n = \omega_n P_n Q_n$ implies $P_n^{-1} Q_n^{-1} = \omega_n^{-1} Q_n^{-1} P_n^{-1}$,
part (i) yields $\mu_2 \mu_1^{-1} = \lambda_2^2 \omega_n^{-1}$ (correcting the $\omega_n$
printed in `arXiv:2606.08215v1`, lines 813 and 835). -/
theorem bipartite_phase_relations {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    ((p.lam1.1 = 1 ∨ p.lam1.1 = -1) ∧ p.mu2.1 * p.mu1.1⁻¹ = p.lam2.1 ^ 2 * (omega n)⁻¹) ∧
    (p.lam'3.1 = 1 ∨ p.lam'3.1 = -1) ∧
    (p.nu1 = p.lam'3 ^ (m / Nat.gcd n m) ∧ p.nu3 = p.lam1 ^ (n / Nat.gcd n m)) ∧
    (p.nu3 ^ (m / Nat.gcd n m) = 1 ∧
      p.nu4 ^ 2 = p.nu1 ^ (n / Nat.gcd n m) * (p.mu2 * p.mu1⁻¹) ^ (n / Nat.gcd n m)) ∧
    p.nu1 ^ (n / Nat.gcd n m) = 1 := by
  have hrel := bipartite_basic_relations n m
  have ht := bipartite_trivial_actions p
  have haut := bipartite_automorphisms p
  have hcomm : ∀ {g₁ g₂ : Sp ![n, m]}, g₁ * g₂ = g₂ * g₁ → ∀ X,
      (Ω g₁).1 ((Ω g₂).1 X) = (Ω g₂).1 ((Ω g₁).1 X) := fun {g₁ g₂} hg X ↦
    congrArg (fun φ : projCliffordGroup ![n, m] ↦ φ.1 X)
      (show Ω g₁ * Ω g₂ = Ω g₂ * Ω g₁ by rw [← map_mul, hg, map_mul])
  have h1a : p.lam1.1 = 1 ∨ p.lam1.1 = -1 := by
    have hc := hcomm hrel.2.2.1.1 (genP1 n m).1
    have hL : (Ω (spAlpha n m)).1 ((Ω (spBeta n m ^ 2)).1 (genP1 n m).1) =
        (p.mu1 * p.mu2⁻¹ * p.lam1⁻¹).1 • (weylOp ![n, m] ![-1, 0] ![0, 0]).1 := by
      rw [haut.1.1, projClifford_smul, projClifford_apply_inv_of_eq _ p.alpha_P1, smul_smul,
        ← Submonoid.coe_mul, genP1_inv]
    have hR : (Ω (spBeta n m ^ 2)).1 ((Ω (spAlpha n m)).1 (genP1 n m).1) =
        (p.mu1 * p.mu2⁻¹ * p.lam1).1 • (weylOp ![n, m] ![-1, 0] ![0, 0]).1 := by
      rw [p.alpha_P1, projClifford_smul, haut.1.1, smul_smul, ← Submonoid.coe_mul,
        mul_comm p.lam1, genP1_inv]
    have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hc.trans hR))
    exact unitary_sq_eq_one_iff_pm.mp (mul_left_cancel heq)
  have h1b : p.mu2.1 * p.mu1.1⁻¹ = p.lam2.1 ^ 2 * (omega n)⁻¹ := by
    have hc := hcomm hrel.2.2.1.1 (genQ1 n m).1
    let ωU : unitary ℂ := ⟨omega n, omega_mem_unitary n⟩
    have hL : (Ω (spAlpha n m)).1 ((Ω (spBeta n m ^ 2)).1 (genQ1 n m).1) =
        (p.mu1 * p.mu2 * p.lam2⁻¹ * ωU).1 • (weylOp ![n, m] ![-1, 0] ![-1, 0]).1 := by
      rw [haut.1.2.1, projClifford_smul, projClifford_apply_inv_of_eq _ p.alpha_Q1, mul_inv_rev,
        genQ1_inv_mul_genP1_inv, scalarUnit_mul_val, smul_smul, smul_smul,
        ← Submonoid.coe_mul, ← Submonoid.coe_mul]
    have hR : (Ω (spBeta n m ^ 2)).1 ((Ω (spAlpha n m)).1 (genQ1 n m).1) =
        (p.lam2 * p.mu1 * p.mu1).1 • (weylOp ![n, m] ![-1, 0] ![-1, 0]).1 := by
      rw [p.alpha_Q1, projClifford_smul, Submonoid.coe_mul, map_mul, haut.1.1, haut.1.2.1,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        ← Submonoid.coe_mul _ (genP1 n m)⁻¹ (genQ1 n m)⁻¹, genP1_inv_mul_genQ1_inv]
      have hphase : p.lam2 * (p.mu1 * p.mu2⁻¹) * (p.mu1 * p.mu2) = p.lam2 * p.mu1 * p.mu1 := by
        rw [mul_assoc p.lam2 (p.mu1 * p.mu2⁻¹), mul_comm p.mu1 p.mu2,
          ← mul_assoc (p.mu1 * p.mu2⁻¹) p.mu2 p.mu1, mul_assoc p.mu1 p.mu2⁻¹ p.mu2,
          inv_mul_cancel, mul_one, ← mul_assoc]
      have hv := congrArg Subtype.val hphase
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    have heq : p.mu1 * p.mu2 * p.lam2⁻¹ * ωU = p.lam2 * p.mu1 * p.mu1 :=
      smul_weylOp_val_inj ![n, m] (hL.symm.trans (hc.trans hR))
    have heqC := congrArg Subtype.val heq
    simp only [Submonoid.coe_mul, unitary_coe_inv, ωU] at heqC
    have hmu1 : p.mu1.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self p.mu1)
    have hlam2 : p.lam2.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self p.lam2)
    have hom : omega n ≠ 0 := omega_ne_zero n
    calc
      p.mu2.1 * p.mu1.1⁻¹ = (p.mu1.1 * p.mu2.1 * p.lam2.1⁻¹ * omega n) *
          (p.lam2.1 * p.mu1.1⁻¹ * p.mu1.1⁻¹ * (omega n)⁻¹) := by
        field_simp [hmu1, hlam2, hom]
      _ = (p.lam2.1 * p.mu1.1 * p.mu1.1) *
          (p.lam2.1 * p.mu1.1⁻¹ * p.mu1.1⁻¹ * (omega n)⁻¹) := by rw [heqC]
      _ = p.lam2.1 ^ 2 * (omega n)⁻¹ := by
        field_simp [hmu1, hlam2, hom]
  have h2 : p.lam'3.1 = 1 ∨ p.lam'3.1 = -1 := by
    have hc := hcomm hrel.2.2.1.2 (genP2 n m).1
    have hL : (Ω (spAlpha' n m)).1 ((Ω (spBeta' n m ^ 2)).1 (genP2 n m).1) =
        (p.mu'3 * p.mu'4⁻¹ * p.lam'3⁻¹).1 • (weylOp ![n, m] ![0, -1] ![0, 0]).1 := by
      rw [haut.2.2.2.1, projClifford_smul, projClifford_apply_inv_of_eq _ p.alpha'_P2, smul_smul,
        ← Submonoid.coe_mul, genP2_inv]
    have hR : (Ω (spBeta' n m ^ 2)).1 ((Ω (spAlpha' n m)).1 (genP2 n m).1) =
        (p.mu'3 * p.mu'4⁻¹ * p.lam'3).1 • (weylOp ![n, m] ![0, -1] ![0, 0]).1 := by
      rw [p.alpha'_P2, projClifford_smul, haut.2.2.2.1, smul_smul, ← Submonoid.coe_mul,
        mul_comm p.lam'3, genP2_inv]
    have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hc.trans hR))
    exact unitary_sq_eq_one_iff_pm.mp (mul_left_cancel heq)
  set a : ℕ := n / Nat.gcd n m
  set b : ℕ := m / Nat.gcd n m
  have haa' : ∀ X, (Ω (spAlpha n m * spAlpha' n m)).1 X =
      (Ω (spAlpha n m)).1 ((Ω (spAlpha' n m)).1 X) := fun X ↦ by rw [map_mul]; rfl
  have h3a : p.nu1 = p.lam'3 ^ b := by
    have hc := hcomm hrel.2.2.2.1 (genQ1 n m).1
    have hL : (Ω (spAlpha n m * spAlpha' n m)).1 ((Ω (spGamma n m)).1 (genQ1 n m).1) =
        (p.nu2 * (p.lam2 * p.lam'3 ^ b)).1 • (weylOp ![n, m] ![1, (b : ℤ)] ![1, 0]).1 := by
      rw [p.gamma_Q1, projClifford_smul, haa', Submonoid.coe_mul, map_mul, ht.2.1.2,
        projClifford_apply_pow_of_eq _ p.alpha'_P2 b, mul_smul_comm, projClifford_smul,
        map_mul, p.alpha_Q1, projClifford_apply_pow_fix _ ht.1.1 b, smul_mul_assoc,
        smul_smul, smul_smul, ← Submonoid.coe_mul _ (genP1 n m * genQ1 n m),
        genP1_mul_genQ1_mul_genP2_pow]
      have hph : p.nu2 * p.lam'3 ^ b * p.lam2 = p.nu2 * (p.lam2 * p.lam'3 ^ b) := by
        rw [mul_assoc, mul_comm (p.lam'3 ^ b)]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    have hR : (Ω (spGamma n m)).1 ((Ω (spAlpha n m * spAlpha' n m)).1 (genQ1 n m).1) =
        (p.nu2 * (p.lam2 * p.nu1)).1 • (weylOp ![n, m] ![1, (b : ℤ)] ![1, 0]).1 := by
      rw [haa', ht.2.1.2, p.alpha_Q1, projClifford_smul, Submonoid.coe_mul, map_mul,
        p.gamma_P1, p.gamma_Q1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        Submonoid.coe_mul _ (genQ1 n m),
        ← Submonoid.coe_mul _ (genQ1 n m) (genP2 n m ^ (m / Nat.gcd n m)),
        ← Submonoid.coe_mul _ (genP1 n m) (genQ1 n m * genP2 n m ^ (m / Nat.gcd n m)),
        ← mul_assoc (genP1 n m), genP1_mul_genQ1_mul_genP2_pow]
      have hph : p.lam2 * p.nu1 * p.nu2 = p.nu2 * (p.lam2 * p.nu1) := mul_comm _ _
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hc.trans hR))
    exact (mul_left_cancel (mul_left_cancel heq)).symm
  have h3b : p.nu3 = p.lam1 ^ a := by
    have hc := hcomm hrel.2.2.2.1 (genQ2 n m).1
    have hL : (Ω (spAlpha n m * spAlpha' n m)).1 ((Ω (spGamma n m)).1 (genQ2 n m).1) =
        (p.nu4 * (p.lam1 ^ a * p.lam'4)).1 • (weylOp ![n, m] ![(a : ℤ), 1] ![0, 1]).1 := by
      rw [p.gamma_Q2, projClifford_smul, haa', Submonoid.coe_mul, map_mul,
        projClifford_apply_pow_fix _ ht.2.1.1 a, p.alpha'_Q2, mul_smul_comm, projClifford_smul,
        Submonoid.coe_mul _ (genP2 n m), map_mul, map_mul,
        projClifford_apply_pow_of_eq _ p.alpha_P1 a, ht.1.1, ht.1.2, smul_mul_assoc,
        smul_smul, smul_smul, ← Submonoid.coe_mul _ (genP2 n m) (genQ2 n m),
        ← Submonoid.coe_mul _ (genP1 n m ^ a) (genP2 n m * genQ2 n m),
        genP1_pow_mul_genP2_mul_genQ2]
      have hph : p.nu4 * p.lam'4 * p.lam1 ^ a = p.nu4 * (p.lam1 ^ a * p.lam'4) := by
        rw [mul_assoc, mul_comm p.lam'4]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    have hR : (Ω (spGamma n m)).1 ((Ω (spAlpha n m * spAlpha' n m)).1 (genQ2 n m).1) =
        (p.nu4 * (p.nu3 * p.lam'4)).1 • (weylOp ![n, m] ![(a : ℤ), 1] ![0, 1]).1 := by
      rw [haa', p.alpha'_Q2, projClifford_smul, projClifford_smul,
        Submonoid.coe_mul _ (genP2 n m), map_mul, ht.1.1, ht.1.2, map_mul, p.gamma_P2, p.gamma_Q2,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        Submonoid.coe_mul _ (genP1 n m ^ (n / Nat.gcd n m)),
        show n / Nat.gcd n m = a from rfl,
        ← Submonoid.coe_mul _ (genP1 n m ^ a) (genQ2 n m),
        ← Submonoid.coe_mul _ (genP2 n m) (genP1 n m ^ a * genQ2 n m),
        ← mul_assoc (genP2 n m), (genP1_comm_genP2 n m).pow_left a |>.symm.eq,
        mul_assoc (genP1 n m ^ a) (genP2 n m) (genQ2 n m), genP1_pow_mul_genP2_mul_genQ2]
      have hph : p.lam'4 * p.nu3 * p.nu4 = p.nu4 * (p.nu3 * p.lam'4) := by
        rw [mul_comm p.lam'4 p.nu3, mul_comm (p.nu3 * p.lam'4) p.nu4]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    have heq := smul_weylOp_val_inj ![n, m] (hL.symm.trans (hc.trans hR))
    have hcancel := mul_left_cancel heq
    rw [mul_comm (p.lam1 ^ a), mul_comm p.nu3] at hcancel
    exact (mul_left_cancel hcancel).symm
  have hbg : ∀ X, (Ω (spBeta n m ^ 2 * spGamma n m)).1 X =
      (Ω (spBeta n m ^ 2)).1 ((Ω (spGamma n m)).1 X) := fun X ↦ by rw [map_mul]; rfl
  have hidBG : ∀ X, (Ω (spBeta n m ^ 2 * spGamma n m)).1
      ((Ω (spBeta n m ^ 2 * spGamma n m)).1 X) = X := fun X ↦ by
    have hsq : Ω (spBeta n m ^ 2 * spGamma n m) * Ω (spBeta n m ^ 2 * spGamma n m) = 1 := by
      rw [← map_mul, ← sq, hrel.2.2.2.2.1, map_one]
    exact congrArg (fun φ : projCliffordGroup ![n, m] ↦ φ.1 X) hsq
  have h4a : p.nu3 ^ b = 1 := by
    have h1 := hidBG (genQ1 n m).1
    have hQ1_comm : (genP2 n m ^ b)⁻¹ * (genQ1 n m)⁻¹ * genP2 n m ^ b = (genQ1 n m)⁻¹ := by
      rw [((genQ1_comm_genP2 n m).symm.pow_left b).inv_left.inv_right.eq, mul_assoc,
        inv_mul_cancel, mul_one]
    have hL : (Ω (spBeta n m ^ 2 * spGamma n m)).1
        ((Ω (spBeta n m ^ 2 * spGamma n m)).1 (genQ1 n m).1) =
        (p.nu3 ^ b).1 • (genQ1 n m).1 := by
      rw [hbg, hbg, p.gamma_Q1, projClifford_smul, Submonoid.coe_mul _ (genQ1 n m), map_mul,
        haut.1.2.1, projClifford_apply_pow_fix _ haut.1.2.2.1 b, smul_mul_assoc, smul_smul,
        ← Submonoid.coe_mul _ p.nu2, projClifford_smul, projClifford_smul, map_mul,
        projClifford_apply_inv_of_eq _ p.gamma_Q1, projClifford_apply_pow_of_eq _ p.gamma_P2 b,
        smul_mul_assoc, mul_smul_comm, smul_smul, projClifford_smul, smul_smul, mul_inv_rev,
        ← Submonoid.coe_mul _ ((genP2 n m ^ b)⁻¹ * (genQ1 n m)⁻¹), hQ1_comm,
        projClifford_apply_inv_of_eq _ haut.1.2.1, inv_inv, smul_smul]
      have hph : p.nu2 * (p.mu1 * p.mu2) * (p.nu2⁻¹ * p.nu3 ^ b) * (p.mu1 * p.mu2)⁻¹ =
          p.nu3 ^ b := by
        rw [mul_assoc p.nu2 (p.mu1 * p.mu2), mul_comm (p.mu1 * p.mu2) (p.nu2⁻¹ * p.nu3 ^ b),
          ← mul_assoc p.nu2 (p.nu2⁻¹ * p.nu3 ^ b), ← mul_assoc p.nu2 p.nu2⁻¹, mul_inv_cancel,
          one_mul, mul_assoc, mul_inv_cancel, mul_one]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    rw [hL] at h1
    have hq : (p.nu3 ^ b).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 =
        (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 := by
      simpa [genQ1_def] using h1
    exact smul_weylOp_val_inj ![n, m] hq
  have h4b : p.nu4 ^ 2 = p.nu1 ^ a * (p.mu2 * p.mu1⁻¹) ^ a := by
    have h2 := hidBG (genQ2 n m).1
    have hL : (Ω (spBeta n m ^ 2 * spGamma n m)).1
        ((Ω (spBeta n m ^ 2 * spGamma n m)).1 (genQ2 n m).1) =
        (p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a).1 • (genQ2 n m).1 := by
      rw [hbg, hbg, p.gamma_Q2, projClifford_smul, Submonoid.coe_mul _ (genP1 n m ^ a), map_mul,
        projClifford_apply_pow_of_eq _ haut.1.1 a, haut.1.2.2.2, smul_mul_assoc, smul_smul,
        ← Submonoid.coe_mul _ p.nu4, projClifford_smul, projClifford_smul, map_mul,
        projClifford_apply_pow_of_eq _ (projClifford_apply_inv_of_eq _ p.gamma_P1) a,
        p.gamma_Q2, smul_mul_assoc, mul_smul_comm, smul_smul, projClifford_smul, smul_smul,
        inv_pow (genP1 n m) a, Submonoid.coe_mul _ (genP1 n m ^ (n / Nat.gcd n m)),
        show n / Nat.gcd n m = a from rfl, ← mul_assoc (((genP1 n m ^ a)⁻¹).1),
        ← Submonoid.coe_mul _ ((genP1 n m ^ a)⁻¹) (genP1 n m ^ a), inv_mul_cancel,
        OneMemClass.coe_one, one_mul, haut.1.2.2.2]
      have hph : p.nu4 * (p.mu1 * p.mu2⁻¹) ^ a * (p.nu1⁻¹ ^ a * p.nu4) =
          p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a := by
        rw [mul_assoc p.nu4 ((p.mu1 * p.mu2⁻¹) ^ a),
          mul_comm ((p.mu1 * p.mu2⁻¹) ^ a) (p.nu1⁻¹ ^ a * p.nu4),
          ← mul_assoc p.nu4 (p.nu1⁻¹ ^ a * p.nu4), mul_comm (p.nu1⁻¹ ^ a) p.nu4,
          ← mul_assoc p.nu4 p.nu4, ← sq, mul_assoc (p.nu4 ^ 2)]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    rw [hL] at h2
    have hq : (p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a).1 •
          (weylOp ![n, m] ![0, 0] ![0, 1]).1 =
        (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![0, 1]).1 := by
      simpa [genQ2_def] using h2
    have hunit : p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a = 1 :=
      smul_weylOp_val_inj ![n, m] hq
    have hinv1 : (p.nu1⁻¹ ^ a)⁻¹ = p.nu1 ^ a := by rw [← inv_pow, inv_inv]
    have hinv2 : ((p.mu1 * p.mu2⁻¹) ^ a)⁻¹ = (p.mu2 * p.mu1⁻¹) ^ a := by
      rw [← inv_pow, mul_inv_rev, inv_inv]
    calc
      p.nu4 ^ 2 = (p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a) *
          (((p.mu1 * p.mu2⁻¹) ^ a)⁻¹ * (p.nu1⁻¹ ^ a)⁻¹) := by
        rw [← mul_assoc (p.nu4 ^ 2 * p.nu1⁻¹ ^ a * (p.mu1 * p.mu2⁻¹) ^ a),
          mul_inv_cancel_right, mul_inv_cancel_right]
      _ = p.nu1 ^ a * (p.mu2 * p.mu1⁻¹) ^ a := by rw [hunit, one_mul, hinv1, hinv2, mul_comm]
  have hb'g : ∀ X, (Ω (spBeta' n m ^ 2 * spGamma n m)).1 X =
      (Ω (spBeta' n m ^ 2)).1 ((Ω (spGamma n m)).1 X) := fun X ↦ by rw [map_mul]; rfl
  have hidB'G : ∀ X, (Ω (spBeta' n m ^ 2 * spGamma n m)).1
      ((Ω (spBeta' n m ^ 2 * spGamma n m)).1 X) = X := fun X ↦ by
    have hsq : Ω (spBeta' n m ^ 2 * spGamma n m) * Ω (spBeta' n m ^ 2 * spGamma n m) = 1 := by
      rw [← map_mul, ← sq, hrel.2.2.2.2.2.2.1, map_one]
    exact congrArg (fun φ : projCliffordGroup ![n, m] ↦ φ.1 X) hsq
  have h5 : p.nu1 ^ a = 1 := by
    have h2 := hidB'G (genQ2 n m).1
    have hQ2_comm : genP1 n m ^ a * (genQ2 n m)⁻¹ * (genP1 n m ^ a)⁻¹ = (genQ2 n m)⁻¹ := by
      rw [((genP1_comm_genQ2 n m).pow_left a).inv_right.eq, mul_assoc, mul_inv_cancel, mul_one]
    have hL : (Ω (spBeta' n m ^ 2 * spGamma n m)).1
        ((Ω (spBeta' n m ^ 2 * spGamma n m)).1 (genQ2 n m).1) =
        (p.nu1 ^ a).1 • (genQ2 n m).1 := by
      rw [hb'g, hb'g, p.gamma_Q2, projClifford_smul, Submonoid.coe_mul _ (genP1 n m ^ a), map_mul,
        projClifford_apply_pow_fix _ haut.2.1 a, haut.2.2.2.2, mul_smul_comm, smul_smul,
        ← Submonoid.coe_mul _ p.nu4, projClifford_smul, projClifford_smul, map_mul,
        projClifford_apply_pow_of_eq _ p.gamma_P1 a, projClifford_apply_inv_of_eq _ p.gamma_Q2,
        smul_mul_assoc, mul_smul_comm, smul_smul, projClifford_smul, smul_smul, mul_inv_rev,
        Submonoid.coe_mul _ (genQ2 n m)⁻¹, show n / Nat.gcd n m = a from rfl,
        ← mul_assoc ((genP1 n m ^ a).1),
        ← Submonoid.coe_mul _ (genP1 n m ^ a) (genQ2 n m)⁻¹,
        ← Submonoid.coe_mul _ (genP1 n m ^ a * (genQ2 n m)⁻¹) (genP1 n m ^ a)⁻¹,
        hQ2_comm, projClifford_apply_inv_of_eq _ haut.2.2.2.2, inv_inv, smul_smul]
      have hph : p.nu4 * (p.mu'3 * p.mu'4) * (p.nu1 ^ a * p.nu4⁻¹) * (p.mu'3 * p.mu'4)⁻¹ =
          p.nu1 ^ a := by
        rw [mul_assoc p.nu4 (p.mu'3 * p.mu'4), mul_comm (p.mu'3 * p.mu'4) (p.nu1 ^ a * p.nu4⁻¹),
          ← mul_assoc p.nu4 (p.nu1 ^ a * p.nu4⁻¹), mul_comm (p.nu1 ^ a) p.nu4⁻¹,
          ← mul_assoc p.nu4 p.nu4⁻¹, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    rw [hL] at h2
    have hq : (p.nu1 ^ a).1 • (weylOp ![n, m] ![0, 0] ![0, 1]).1 =
        (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![0, 1]).1 := by
      simpa [genQ2_def] using h2
    exact smul_weylOp_val_inj ![n, m] hq
  exact ⟨⟨h1a, h1b⟩, h2, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, h5⟩

/-! ### Proposition 4.6, Lemma 4.7, and Lemma 4.8: power actions and order constraints -/

/-- Proposition 4.6(i) (`\label{proposition 3.1}`): inductive action of $\Omega_{\gamma^t}$ on
the four bipartite Weyl generators for all $t \in \mathbb{N}$. -/
theorem bipartite_gamma_pow_action {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) (t : ℕ) :
    (Ω (spGamma n m ^ t)).1 (genP1 n m).1 = (p.nu1 ^ t).1 • (genP1 n m).1 ∧
    (Ω (spGamma n m ^ t)).1 (genQ1 n m).1 =
      (p.nu2 ^ t * p.nu3 ^ (m / Nat.gcd n m * ∑ ℓ ∈ Finset.range t, ℓ)).1 •
        (genQ1 n m * genP2 n m ^ (t * (m / Nat.gcd n m))).1 ∧
    (Ω (spGamma n m ^ t)).1 (genP2 n m).1 = (p.nu3 ^ t).1 • (genP2 n m).1 ∧
    (Ω (spGamma n m ^ t)).1 (genQ2 n m).1 =
      (p.nu4 ^ t * p.nu1 ^ (n / Nat.gcd n m * ∑ ℓ ∈ Finset.range t, ℓ)).1 •
        (genP1 n m ^ (t * (n / Nat.gcd n m)) * genQ2 n m).1 := by
  set a : ℕ := n / Nat.gcd n m
  set b : ℕ := m / Nat.gcd n m
  have hP1 : ∀ s : ℕ, (Ω (spGamma n m ^ s)).1 (genP1 n m).1 = (p.nu1 ^ s).1 • (genP1 n m).1 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', map_mul]; change (Ω (spGamma n m)).1 ((Ω (spGamma n m ^ s)).1 _) = _
      rw [ih, projClifford_smul, p.gamma_P1, smul_smul, ← Submonoid.coe_mul, ← pow_succ]
  have hP2 : ∀ s : ℕ, (Ω (spGamma n m ^ s)).1 (genP2 n m).1 = (p.nu3 ^ s).1 • (genP2 n m).1 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', map_mul]; change (Ω (spGamma n m)).1 ((Ω (spGamma n m ^ s)).1 _) = _
      rw [ih, projClifford_smul, p.gamma_P2, smul_smul, ← Submonoid.coe_mul, ← pow_succ]
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ∀ X, (Ω (spGamma n m ^ (t + 1))).1 X =
        (Ω (spGamma n m)).1 ((Ω (spGamma n m ^ t)).1 X) := fun X ↦ by
      rw [pow_succ', map_mul]; rfl
    refine ⟨hP1 (t + 1), ?_, hP2 (t + 1), ?_⟩
    · rw [hstep, ih.2.1, projClifford_smul, Submonoid.coe_mul _ (genQ1 n m), map_mul, p.gamma_Q1,
        projClifford_apply_pow_of_eq _ p.gamma_P2 (t * b), smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_smul,
        ← Submonoid.coe_mul _ (genQ1 n m * genP2 n m ^ b) (genP2 n m ^ (t * b)),
        mul_assoc (genQ1 n m), ← pow_add, show b + t * b = (t + 1) * b from by ring,
        Finset.sum_range_succ, mul_add]
      have hph : (p.nu2 ^ t * p.nu3 ^ (b * ∑ ℓ ∈ Finset.range t, ℓ)) *
          (p.nu2 * p.nu3 ^ (t * b)) =
          p.nu2 ^ (t + 1) * p.nu3 ^ (b * ∑ ℓ ∈ Finset.range t, ℓ + b * t) := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
        rw [pow_succ, pow_add, mul_comm t b]; ring
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]
    · rw [hstep, ih.2.2.2, projClifford_smul, Submonoid.coe_mul _ (genP1 n m ^ (t * a)), map_mul,
        projClifford_apply_pow_of_eq _ p.gamma_P1 (t * a), p.gamma_Q2, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_smul,
        ← Submonoid.coe_mul _ (genP1 n m ^ (t * a)) (genP1 n m ^ a * genQ2 n m),
        ← mul_assoc (genP1 n m ^ (t * a)), ← pow_add,
        show t * a + a = (t + 1) * a from by ring, Finset.sum_range_succ, mul_add]
      have hph : (p.nu4 ^ t * p.nu1 ^ (a * ∑ ℓ ∈ Finset.range t, ℓ)) *
          (p.nu1 ^ (t * a) * p.nu4) =
          p.nu4 ^ (t + 1) * p.nu1 ^ (a * ∑ ℓ ∈ Finset.range t, ℓ + a * t) := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
        rw [pow_succ, pow_add, mul_comm t a]; ring
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
      rw [hv]

/-- Proposition 4.6(ii) (`\label{proposition 3.1}`): inductive action of $\Omega_{\alpha^t}$ on
the four bipartite Weyl generators for all $t \in \mathbb{N}$. -/
theorem bipartite_alpha_pow_action {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) (t : ℕ) :
    (Ω (spAlpha n m ^ t)).1 (genP1 n m).1 = (p.lam1 ^ t).1 • (genP1 n m).1 ∧
    (Ω (spAlpha n m ^ t)).1 (genQ1 n m).1 =
      (p.lam2 ^ t * p.lam1 ^ ∑ ℓ ∈ Finset.range t, ℓ).1 •
        (genP1 n m ^ t * genQ1 n m).1 ∧
    (Ω (spAlpha n m ^ t)).1 (genP2 n m).1 = (genP2 n m).1 ∧
    (Ω (spAlpha n m ^ t)).1 (genQ2 n m).1 = (genQ2 n m).1 := by
  have ht := bipartite_trivial_actions p
  have hP1 : ∀ s : ℕ, (Ω (spAlpha n m ^ s)).1 (genP1 n m).1 = (p.lam1 ^ s).1 • (genP1 n m).1 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', map_mul]; change (Ω (spAlpha n m)).1 ((Ω (spAlpha n m ^ s)).1 _) = _
      rw [ih, projClifford_smul, p.alpha_P1, smul_smul, ← Submonoid.coe_mul, ← pow_succ]
  have hP2 : ∀ s : ℕ, (Ω (spAlpha n m ^ s)).1 (genP2 n m).1 = (genP2 n m).1 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', map_mul]; exact (congrArg (Ω (spAlpha n m)).1 ih).trans ht.1.1
  have hQ2 : ∀ s : ℕ, (Ω (spAlpha n m ^ s)).1 (genQ2 n m).1 = (genQ2 n m).1 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', map_mul]; exact (congrArg (Ω (spAlpha n m)).1 ih).trans ht.1.2
  refine ⟨hP1 t, ?_, hP2 t, hQ2 t⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (Ω (spAlpha n m ^ (t + 1))).1 (genQ1 n m).1 =
        (Ω (spAlpha n m)).1 ((Ω (spAlpha n m ^ t)).1 (genQ1 n m).1) := by
      rw [pow_succ', map_mul]; rfl
    rw [hstep, ih, projClifford_smul, Submonoid.coe_mul _ (genP1 n m ^ t), map_mul,
      projClifford_apply_pow_of_eq _ p.alpha_P1 t, p.alpha_Q1, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, ← Submonoid.coe_mul _ (genP1 n m ^ t) (genP1 n m * genQ1 n m),
      ← mul_assoc (genP1 n m ^ t), ← pow_succ, Finset.sum_range_succ]
    have hph : (p.lam2 ^ t * p.lam1 ^ ∑ ℓ ∈ Finset.range t, ℓ) * (p.lam1 ^ t * p.lam2) =
        p.lam2 ^ (t + 1) * p.lam1 ^ (∑ ℓ ∈ Finset.range t, ℓ + t) := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [pow_succ, pow_add]; ring
    have hv := congrArg Subtype.val hph
    simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢
    rw [hv]

/-- Lemma 4.7 (`\label{lemma 2.5}`): phase constraints from $\gamma^{\gcd(n, m)} = 1$ and
$\alpha^n = 1$. -/
theorem bipartite_order_phase_relations {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    p.nu2 ^ Nat.gcd n m * p.nu3 ^ (m / Nat.gcd n m * Nat.choose (Nat.gcd n m) 2) = 1 ∧
    p.nu4 ^ Nat.gcd n m * p.nu1 ^ (n / Nat.gcd n m * Nat.choose (Nat.gcd n m) 2) = 1 ∧
    p.lam2 ^ n * p.lam1 ^ Nat.choose n 2 = 1 := by
  have hrel := bipartite_basic_relations n m
  set d : ℕ := Nat.gcd n m
  set a : ℕ := n / d
  set b : ℕ := m / d
  have hd_eq : d * b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hc_eq : d * a = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hsum_d : ∑ ℓ ∈ Finset.range d, ℓ = Nat.choose d 2 :=
    (Finset.sum_range_id d).trans (Nat.choose_two_right d).symm
  have hsum_n : ∑ ℓ ∈ Finset.range n, ℓ = Nat.choose n 2 :=
    (Finset.sum_range_id n).trans (Nat.choose_two_right n).symm
  have hg := bipartite_gamma_pow_action p d
  have ha := bipartite_alpha_pow_action p n
  have hG1 : Ω (spGamma n m ^ d) = 1 := by rw [hrel.2.1.1, map_one]
  have hA1 : Ω (spAlpha n m ^ n) = 1 := by rw [hrel.2.1.2.1, map_one]
  refine ⟨?_, ?_, ?_⟩
  · have hq := hg.2.1
    rw [hG1, OneMemClass.coe_one, MulAut.one_apply, hd_eq, genP2_pow_snd, mul_one, hsum_d] at hq
    have hq' : (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 =
        (p.nu2 ^ d * p.nu3 ^ (b * Nat.choose d 2)).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 := by
      simpa [genQ1_def] using hq
    exact (smul_weylOp_val_inj ![n, m] hq').symm
  · have hq := hg.2.2.2
    rw [hG1, OneMemClass.coe_one, MulAut.one_apply, hc_eq, genP1_pow_fst, one_mul, hsum_d] at hq
    have hq' : (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![0, 1]).1 =
        (p.nu4 ^ d * p.nu1 ^ (a * Nat.choose d 2)).1 • (weylOp ![n, m] ![0, 0] ![0, 1]).1 := by
      simpa [genQ2_def] using hq
    exact (smul_weylOp_val_inj ![n, m] hq').symm
  · have hq := ha.2.1
    rw [hA1, OneMemClass.coe_one, MulAut.one_apply, genP1_pow_fst, one_mul, hsum_n] at hq
    have hq' : (1 : unitary ℂ).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 =
        (p.lam2 ^ n * p.lam1 ^ Nat.choose n 2).1 • (weylOp ![n, m] ![0, 0] ![1, 0]).1 := by
      simpa [genQ1_def] using hq
    exact (smul_weylOp_val_inj ![n, m] hq').symm

/-- Corrected Lemma 4.8 (`\label{lemma 3.4}`): simplified phase relations. Because Lemma 4.5(i)
carries $\omega_n^{-1}$, part (iii) has $\nu_4^2 = \lambda_2^{2a} \omega_{\gcd(n, m)}^{-1}$
(correcting $\omega_d$ on line 974 of `arXiv:2606.08215v1`). -/
theorem bipartite_simplified_phase_relations {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    let d := Nat.gcd n m
    let a := n / d
    let b := m / d
    ((p.lam1.1 = 1 ∨ p.lam1.1 = -1) ∧ p.lam1 ^ (a * b) = 1 ∧
      (p.lam'3.1 = 1 ∨ p.lam'3.1 = -1) ∧ p.lam'3 ^ (a * b) = 1) ∧
    (p.nu4 ^ d = p.lam'3 ^ (a * b * Nat.choose d 2) ∧ p.lam2 ^ n = p.lam1 ^ Nat.choose n 2) ∧
    p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * a) * (omega d)⁻¹ := by
  dsimp only
  set d := Nat.gcd n m
  set a := n / d
  set b := m / d
  have h45 := bipartite_phase_relations p
  have h47 := bipartite_order_phase_relations p
  have h1a : p.lam1 ^ (a * b) = 1 := by
    rw [pow_mul, ← h45.2.2.1.2, h45.2.2.2.1.1]
  have h1b : p.lam'3 ^ (a * b) = 1 := by
    rw [mul_comm a b, pow_mul, ← h45.2.2.1.1, h45.2.2.2.2]
  have h2a : p.nu4 ^ d = p.lam'3 ^ (a * b * Nat.choose d 2) := by
    have hinv : p.lam'3⁻¹ = p.lam'3 := unitary_sq_eq_one_iff_pm.mpr h45.2.1
    have heq : p.nu4 ^ d * p.lam'3 ^ (a * b * Nat.choose d 2) = 1 := by
      have h := h47.2.1
      rw [h45.2.2.1.1, ← pow_mul] at h
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    calc
      p.nu4 ^ d = (p.nu4 ^ d * p.lam'3 ^ (a * b * Nat.choose d 2)) *
          (p.lam'3 ^ (a * b * Nat.choose d 2))⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = (p.lam'3⁻¹) ^ (a * b * Nat.choose d 2) := by rw [heq, one_mul, inv_pow]
      _ = p.lam'3 ^ (a * b * Nat.choose d 2) := by rw [hinv]
  have h2b : p.lam2 ^ n = p.lam1 ^ Nat.choose n 2 := by
    have hinv : p.lam1⁻¹ = p.lam1 := unitary_sq_eq_one_iff_pm.mpr h45.1.1
    calc
      p.lam2 ^ n = (p.lam2 ^ n * p.lam1 ^ Nat.choose n 2) *
          (p.lam1 ^ Nat.choose n 2)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = (p.lam1⁻¹) ^ Nat.choose n 2 := by rw [h47.2.2, one_mul, inv_pow]
      _ = p.lam1 ^ Nat.choose n 2 := by rw [hinv]
  have h3 : p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * a) * (omega d)⁻¹ := by
    have hnu : p.nu4 ^ 2 = (p.mu2 * p.mu1⁻¹) ^ a := by
      rw [h45.2.2.2.1.2, h45.2.2.2.2, one_mul]
    have hnuC := congrArg Subtype.val hnu
    simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, unitary_coe_inv] at hnuC
    rw [h45.1.2, mul_pow, ← pow_mul, inv_pow, omega_div_pow (Nat.gcd_dvd_left n m) (NeZero.ne n)]
      at hnuC
    exact hnuC
  exact ⟨⟨h45.1.1, h1a, h45.2.1, h1b⟩, ⟨h2a, h2b⟩, h3⟩

/-! ### Lemma 4.9 and Proposition 4.10: obstruction for $n \equiv m \equiv 2 \pmod 4$ -/

private lemma odd_div_gcd_of_two_mod_four {n m : ℕ} (hn : n % 4 = 2) (hm : m % 4 = 2) :
    Odd (n / Nat.gcd n m) := by
  have h2d : 2 ∣ Nat.gcd n m := Nat.dvd_gcd (by omega) (by omega)
  rcases h2d with ⟨k, hk⟩
  rw [Nat.odd_iff]
  by_contra hne
  have ha2 : 2 ∣ n / Nat.gcd n m := Nat.dvd_of_mod_eq_zero (by omega)
  rcases ha2 with ⟨r, hr⟩
  have hn_eq : n = 4 * (k * r) := by
    calc
      n = Nat.gcd n m * (n / Nat.gcd n m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
      _ = (2 * k) * (2 * r) := by rw [hr, hk]
      _ = 4 * (k * r) := by ring
  omega

private lemma eq_one_of_pm_of_odd_pow_eq_one {z : unitary ℂ} (hz : z.1 = 1 ∨ z.1 = -1)
    {k : ℕ} (hk : Odd k) (hpow : z ^ k = 1) : z = 1 := by
  rcases hz with h1 | hneg
  · exact Subtype.ext h1
  · exfalso
    have hc := congrArg Subtype.val hpow
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, hneg, hk.neg_one_pow] at hc
    norm_num at hc

/-- Lemma 4.9 (`\label{lemma 4.1}`): when $n \equiv m \equiv 2 \pmod 4$, the obstruction signs
trivialize: $\lambda_1 = \lambda'_3 = 1$, $\nu_4^{\gcd(n, m)} = 1$, and $\lambda_2^n = 1$. -/
theorem bipartite_two_mod_four_phases {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω)
    (hn : n % 4 = 2) (hm : m % 4 = 2) :
    p.lam1 = 1 ∧ p.lam'3 = 1 ∧ p.nu4 ^ Nat.gcd n m = 1 ∧ p.lam2 ^ n = 1 := by
  have h48 := bipartite_simplified_phase_relations p
  have ha_odd : Odd (n / Nat.gcd n m) := odd_div_gcd_of_two_mod_four hn hm
  have hb_odd : Odd (m / Nat.gcd n m) := by
    simpa [Nat.gcd_comm] using odd_div_gcd_of_two_mod_four hm hn
  have hab_odd : Odd (n / Nat.gcd n m * (m / Nat.gcd n m)) := ha_odd.mul hb_odd
  have hlam1 : p.lam1 = 1 := eq_one_of_pm_of_odd_pow_eq_one h48.1.1 hab_odd h48.1.2.1
  have hlam'3 : p.lam'3 = 1 := eq_one_of_pm_of_odd_pow_eq_one h48.1.2.2.1 hab_odd h48.1.2.2.2
  have hnu4 : p.nu4 ^ Nat.gcd n m = 1 := by rw [h48.2.1.1, hlam'3, one_pow]
  have hlam2 : p.lam2 ^ n = 1 := by rw [h48.2.1.2, hlam1, one_pow]
  exact ⟨hlam1, hlam'3, hnu4, hlam2⟩

/-- Proposition 4.10 (`\label{composite_system_semidirect}`): when $n \equiv m \equiv 2 \pmod 4$,
the natural exact sequence
$1 \to \overline{\mathcal{H}}_{(n, m)} \to \overline{\mathcal{C}}_{(n, m)} \to \mathrm{Sp}_{[n, m]}
\to 1$ has no right splitting homomorphism. -/
theorem bipartite_two_mod_four_isEmpty_splitting {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n % 4 = 2) (hm : m % 4 = 2) :
    IsEmpty (projCliffordExtension ![n, m]).Splitting := by
  refine ⟨fun Ω ↦ ?_⟩
  let p := extractBipartitePhases Ω
  have h48 := bipartite_simplified_phase_relations p
  have h49 := bipartite_two_mod_four_phases p hn hm
  set d := Nat.gcd n m
  set a := n / d
  have h2d : 2 ∣ d := Nat.dvd_gcd (by omega) (by omega)
  rcases h2d with ⟨k, hk⟩
  have hd_ne : d ≠ 0 := Nat.gcd_ne_zero_left (NeZero.ne n)
  have hk_ne : k ≠ 0 := fun hk0 ↦ hd_ne (by rw [hk, hk0, mul_zero])
  have : NeZero k := ⟨hk_ne⟩
  have hn_eq : 2 * a * k = n := by
    calc
      2 * a * k = (2 * k) * a := by ring
      _ = d * a := by rw [← hk]
      _ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have h1 : p.nu4.1 ^ d = 1 := by
    have hc := congrArg Subtype.val h49.2.2.1
    simpa [SubmonoidClass.coe_pow] using hc
  have hlam2n : p.lam2.1 ^ n = 1 := by
    have hc := congrArg Subtype.val h49.2.2.2
    simpa [SubmonoidClass.coe_pow] using hc
  have hcontra : (1 : ℂ) = -1 := by
    calc
      (1 : ℂ) = p.nu4.1 ^ d := h1.symm
      _ = (p.nu4.1 ^ 2) ^ k := by rw [hk, pow_mul]
      _ = (p.lam2.1 ^ (2 * a) * (omega d)⁻¹) ^ k := by rw [h48.2.2]
      _ = p.lam2.1 ^ (2 * a * k) * ((omega (2 * k)) ^ k)⁻¹ := by
        rw [mul_pow, ← pow_mul, inv_pow, ← hk]
      _ = 1 * (-1 : ℂ)⁻¹ := by rw [hn_eq, hlam2n, omega_two_mul_pow k]
      _ = -1 := by norm_num
  norm_num at hcontra

end Papers.arxiv_2606_08215
