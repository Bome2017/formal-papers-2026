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

public import Papers.arxiv_2606_08215.BipartiteObstruction
public import Papers.arxiv_2606_08215.ExactSequences
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Splitting of Clifford Extensions When $4 \mid \prod_i d_i$

This module formalizes Section 5 of `arXiv:2606.08215v1`, proving that neither the linear nor the
projective Clifford extension splits whenever $4 \mid \prod_{i=1}^k d_i$:
* Theorem 5.1 (`\label{cyclic}`): `cyclic_four_dvd_isEmpty_projCliffordSplitting` and
  `cyclic_four_dvd_isEmpty_cliffordSplitting` for a single qudit with $4 \mid n$;
* Theorem 5.2 (`\label{main_theorem_1}`): `four_dvd_prod_isEmpty_projCliffordSplitting`,
  `four_dvd_prod_isEmpty_cliffordSplitting`, and `four_dvd_prod_isEmpty_splittings` for composite
  systems with $4 \mid \prod_{i=1}^k d_i$, reducing to Theorem 5.1 or Proposition 4.10
  (`bipartite_two_mod_four_isEmpty_splitting`).

All results in this module are proved unconditionally under standard Lean axioms.

## Source correspondence

* `arXiv:2606.08215v1`, Section 5 (lines 1024–1041): Theorem 5.1 (`\label{cyclic}`) and
  Theorem 5.2 (`\label{main_theorem_1}`).
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-- Nonzero dimension instance for a singleton qudit tuple `![n]`. -/
scoped instance instNeZeroSingleton (n : ℕ) [hn : NeZero n] (i : Fin 1) :
    NeZero ((![n] : Fin 1 → ℕ) i) := by
  fin_cases i
  exact hn

/-! ### Helper identities for Theorem 5.1 (single qudit with $4 \mid n$) -/

private lemma T2Mat_symp : T2Matᵀ * J2 * T2Mat = J2 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma J2_symp : J2ᵀ * J2 * J2 = J2 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma T2Mat_pow (t : ℕ) : T2Mat ^ t = Matrix.of ![![1, (t : ℤ)], ![0, 1]] := by
  induction t with
  | zero => ext α β; fin_cases α <;> fin_cases β <;> simp
  | succ t ih =>
    rw [pow_succ, ih]
    ext α β; fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma unitary_coe_inv (z : unitary ℂ) : (z⁻¹).1 = z.1⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one])

private lemma negOne_mem_unitary : (-1 : ℂ) ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self]; simp

private def negOneU : unitary ℂ := ⟨-1, negOne_mem_unitary⟩

private abbrev smatAlpha1 (n : ℕ) : SMat ![n] := ⟨fun _ _ ↦ T2Mat⟩
private abbrev smatBeta1 (n : ℕ) : SMat ![n] := ⟨fun _ _ ↦ J2⟩

private lemma smat_single_symp (n : ℕ) [NeZero n] {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : Mᵀ * J2 * M = J2) :
    (({ blk := fun _ _ ↦ M } : SMat ![n]).adjoint * SMat.J ![n] *
      { blk := fun _ _ ↦ M }).Congruent (SMat.J ![n]) := by
  have h : ({ blk := fun _ _ ↦ M } : SMat ![n]).adjoint * SMat.J ![n] *
      { blk := fun _ _ ↦ M } = SMat.J ![n] :=
    SMat.ext fun i l ↦ by fin_cases i; fin_cases l; simp [hM]
  rw [h]; exact SMat.congruent_refl _

private def spAlpha1 (n : ℕ) [NeZero n] : Sp ![n] :=
  Sp.mkOfSMat (smatAlpha1 n) (smat_single_symp n T2Mat_symp)

private def spBeta1 (n : ℕ) [NeZero n] : Sp ![n] :=
  Sp.mkOfSMat (smatBeta1 n) (smat_single_symp n J2_symp)

private lemma spAlpha1_def (n : ℕ) [NeZero n] :
    spAlpha1 n = Sp.mkOfSMat (smatAlpha1 n) (smat_single_symp n T2Mat_symp) := rfl

private lemma spBeta1_def (n : ℕ) [NeZero n] :
    spBeta1 n = Sp.mkOfSMat (smatBeta1 n) (smat_single_symp n J2_symp) := rfl

private lemma sp_mkOfSMat_pow {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d)) (t : ℕ) :
    (Sp.mkOfSMat A hA) ^ t =
      Sp.mkOfSMat (A ^ t) (by
        induction t with
        | zero => rw [pow_zero]; exact SMat.one_symp d
        | succ t ih => rw [pow_succ]; exact SMat.mul_symp ih hA) := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih => simp only [pow_succ, ih, Sp.mkOfSMat_mul]

private lemma smatAlpha1_pow (n : ℕ) [NeZero n] (t : ℕ) :
    smatAlpha1 n ^ t = ⟨fun _ _ ↦ T2Mat ^ t⟩ := by
  induction t with
  | zero => exact SMat.ext fun i j ↦ by fin_cases i; fin_cases j; simp
  | succ t ih =>
    rw [pow_succ, ih]
    exact SMat.ext fun i j ↦ by fin_cases i; fin_cases j; simp [SMat.mul_blk, smatAlpha1, pow_succ]

private lemma spAlpha1_pow_n (n : ℕ) [NeZero n] : spAlpha1 n ^ n = 1 := by
  rw [spAlpha1_def, sp_mkOfSMat_pow, ← Sp.mkOfSMat_one (SMat.one_symp ![n]), Sp.mkOfSMat_eq_iff,
    SMat.congruent_iff_gcd, smatAlpha1_pow]
  intro i j α β; fin_cases i; fin_cases j
  simp only [Nat.gcd_self, SMat.one_blk, ↓reduceIte, T2Mat_pow]
  fin_cases α <;> fin_cases β <;> simp

private noncomputable def singleP (n : ℕ) [NeZero n] : Matrix.unitaryGroup (MultiIdx ![n]) ℂ :=
  weylOp ![n] ![1] ![0]

private noncomputable def singleQ (n : ℕ) [NeZero n] : Matrix.unitaryGroup (MultiIdx ![n]) ℂ :=
  weylOp ![n] ![0] ![1]

private lemma weylOp_mul_single (n : ℕ) [NeZero n] {a₁ b₁ a₂ b₂ a' b' : Fin 1 → ℤ}
    (h : a₂ 0 * b₁ 0 = 0) (ha : a₁ 0 + a₂ 0 = a' 0) (hb : b₁ 0 + b₂ 0 = b' 0) :
    weylOp ![n] a₁ b₁ * weylOp ![n] a₂ b₂ = weylOp ![n] a' b' := by
  rw [weylOp_mul, show a₁ + a₂ = a' from funext fun i ↦ by fin_cases i; exact ha,
    show b₁ + b₂ = b' from funext fun i ↦ by fin_cases i; exact hb]
  have hph : (⟨∏ i : Fin 1, (omega (![n] i)) ^ (a₂ i * b₁ i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (![n] i) _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [h])
  rw [hph, scalarUnit_one, one_mul]

private lemma weylOp_inv_single (n : ℕ) [NeZero n] {a b a' b' : Fin 1 → ℤ}
    (h : a 0 * b 0 = 0) (ha : -a 0 = a' 0) (hb : -b 0 = b' 0) :
    (weylOp ![n] a b)⁻¹ = weylOp ![n] a' b' := by
  rw [weylOp_inv, show -a = a' from funext fun i ↦ by fin_cases i; exact ha,
    show -b = b' from funext fun i ↦ by fin_cases i; exact hb]
  have hph : (⟨∏ i : Fin 1, (omega (![n] i)) ^ (a i * b i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (![n] i) _⟩ : unitary ℂ) = 1 :=
    Subtype.ext (by simp [h])
  rw [hph, scalarUnit_one, one_mul]

private lemma singleP_pow (n : ℕ) [NeZero n] (t : ℕ) :
    singleP n ^ t = weylOp ![n] ![(t : ℤ)] ![0] := by
  induction t with
  | zero =>
    have hz : (![(0 : ℤ)] : Fin 1 → ℤ) = 0 := funext fun i ↦ by fin_cases i; simp
    rw [pow_zero, Nat.cast_zero, hz, weylOp_zero]
  | succ t ih =>
    rw [pow_succ, ih, singleP]
    exact weylOp_mul_single n (by simp) (by simp [Nat.cast_add]) (by simp)

private lemma singleQ_pow (n : ℕ) [NeZero n] (t : ℕ) :
    singleQ n ^ t = weylOp ![n] ![0] ![(t : ℤ)] := by
  induction t with
  | zero =>
    have hz : (![(0 : ℤ)] : Fin 1 → ℤ) = 0 := funext fun i ↦ by fin_cases i; simp
    rw [pow_zero, Nat.cast_zero, hz, weylOp_zero]
  | succ t ih =>
    rw [pow_succ, ih, singleQ]
    exact weylOp_mul_single n (by simp) (by simp) (by simp [Nat.cast_add])

private lemma singleP_pow_n (n : ℕ) [NeZero n] : singleP n ^ n = 1 := by
  rw [singleP_pow, ← weylOp_zero ![n]]
  refine weylOp_congr ![n] (fun i ↦ ?_) (fun i ↦ by fin_cases i; simp)
  fin_cases i; change ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n)
  rw [Int.cast_natCast, Int.cast_zero, ZMod.natCast_self]

private lemma singleQ_pow_n (n : ℕ) [NeZero n] : singleQ n ^ n = 1 := by
  rw [singleQ_pow, ← weylOp_zero ![n]]
  refine weylOp_congr ![n] (fun i ↦ by fin_cases i; simp) (fun i ↦ ?_)
  fin_cases i; change ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n)
  rw [Int.cast_natCast, Int.cast_zero, ZMod.natCast_self]

private lemma singleP_inv (n : ℕ) [NeZero n] : (singleP n)⁻¹ = weylOp ![n] ![-1] ![0] :=
  weylOp_inv_single n (by simp) (by simp) (by simp)

private lemma singleQ_inv (n : ℕ) [NeZero n] : (singleQ n)⁻¹ = weylOp ![n] ![0] ![-1] :=
  weylOp_inv_single n (by simp) (by simp) (by simp)

private lemma singleP_mul_singleQ (n : ℕ) [NeZero n] :
    singleP n * singleQ n = weylOp ![n] ![1] ![1] :=
  weylOp_mul_single n (by simp) (by simp) (by simp)

private lemma singleP_inv_mul_singleQ_inv (n : ℕ) [NeZero n] :
    (singleP n)⁻¹ * (singleQ n)⁻¹ = weylOp ![n] ![-1] ![-1] := by
  rw [singleP_inv, singleQ_inv]; exact weylOp_mul_single n (by simp) (by simp) (by simp)

private lemma singleQ_inv_mul_singleP_inv (n : ℕ) [NeZero n] :
    (singleQ n)⁻¹ * (singleP n)⁻¹ =
      scalarUnit (MultiIdx ![n]) ⟨omega n, omega_mem_unitary n⟩ * weylOp ![n] ![-1] ![-1] := by
  rw [singleQ_inv, singleP_inv, weylOp_mul]
  have hph : (⟨∏ i : Fin 1, (omega (![n] i)) ^ ((![-1] : Fin 1 → ℤ) i * ![-1] i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) =
      ⟨omega n, omega_mem_unitary n⟩ := Subtype.ext (by simp)
  have ha : (![0] : Fin 1 → ℤ) + ![-1] = ![-1] := by ext i; fin_cases i; simp
  have hb : (![-1] : Fin 1 → ℤ) + ![0] = ![-1] := by ext i; fin_cases i; simp
  rw [hph, ha, hb]

private lemma smatAlpha1_act (n : ℕ) [NeZero n] (a b : Fin 1 → ℤ) :
    (smatAlpha1 n).actFst a b = ![a 0 + b 0] ∧ (smatAlpha1 n).actSnd a b = ![b 0] := by
  have hed : (n : ℤ) / (n : ℤ) = 1 := Int.ediv_self (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact ⟨by ext i; fin_cases i; simp [SMat.actFst_apply, smatAlpha1, hed],
    by ext i; fin_cases i; simp [SMat.actSnd_apply, smatAlpha1, hed]⟩

private lemma smatBeta1_act (n : ℕ) [NeZero n] (a b : Fin 1 → ℤ) :
    (smatBeta1 n).actFst a b = ![b 0] ∧ (smatBeta1 n).actSnd a b = ![-a 0] := by
  have hed : (n : ℤ) / (n : ℤ) = 1 := Int.ediv_self (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact ⟨by ext i; fin_cases i; simp [SMat.actFst_apply, smatBeta1, hed],
    by ext i; fin_cases i; simp [SMat.actSnd_apply, smatBeta1, hed]⟩

private lemma splitting_single_act (n : ℕ) [NeZero n]
    (Ω : (projCliffordExtension ![n]).Splitting) {H : SMat ![n]}
    (hH : (H.adjoint * SMat.J ![n] * H).Congruent (SMat.J ![n])) (a b : Fin 1 → ℤ) :
    ∃ z : unitary ℂ, (Ω (Sp.mkOfSMat H hH)).1 (weylOp ![n] a b).1 =
      z.1 • (weylOp ![n] (H.actFst a b) (H.actSnd a b)).1 := by
  have hs : IsSympAction ![n] (Ω (Sp.mkOfSMat H hH)).1 (Sp.mkOfSMat H hH) := by
    have hr := Ω.rightHom_splitting (Sp.mkOfSMat H hH)
    rw [projCliffordExtension_rightHom] at hr
    exact (projCliffordToSp_eq_iff ![n] _ _).mp hr
  rw [isSympAction_def] at hs
  obtain ⟨z, hz⟩ := hs H (Sp.mkOfSMat_val H hH).symm a b
  exact ⟨z, by simpa [scalarUnit_mul_val] using hz⟩

private lemma even_choose_two_of_four_dvd {n : ℕ} (hn : 4 ∣ n) : Even (Nat.choose n 2) := by
  rcases hn with ⟨m, rfl⟩
  rw [Nat.choose_two_right]
  cases m with
  | zero => simp
  | succ m =>
    have hmul : 4 * (m + 1) * (4 * (m + 1) - 1) = 2 * (2 * (m + 1) * (4 * m + 3)) := by
      rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega]; ring
    rw [hmul, Nat.mul_div_right _ Nat.zero_lt_two]
    exact ⟨(m + 1) * (4 * m + 3), by ring⟩

private lemma inv_eq_self_of_sq_eq_one {G : Type*} [Group G] {x : G} (h : x ^ 2 = 1) :
    x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using h)

/-! ### Theorem 5.1 (`\label{cyclic}`): Single qudit with $4 \mid n$ -/

/-- Projective single-qudit non-splitting: when $4 \mid n$, the single-qudit projective
Clifford extension $1 \to \overline{\mathcal{H}}_n \to \overline{\mathcal{C}}_n \to
\mathrm{Sp}_{[n]} \to 1$ has no right splitting homomorphism. -/
theorem cyclic_four_dvd_isEmpty_projCliffordSplitting (n : ℕ) [NeZero n] (hn : 4 ∣ n) :
    IsEmpty (projCliffordExtension ![n]).Splitting := by
  refine ⟨fun Ω ↦ ?_⟩
  have hcomm : ∀ {g₁ g₂ : Sp ![n]}, g₁ * g₂ = g₂ * g₁ → ∀ X,
      (Ω g₁).1 ((Ω g₂).1 X) = (Ω g₂).1 ((Ω g₁).1 X) := fun {g₁ g₂} hg X ↦
    congrArg (fun φ : projCliffordGroup ![n] ↦ φ.1 X)
      (show Ω g₁ * Ω g₂ = Ω g₂ * Ω g₁ by rw [← map_mul, hg, map_mul])
  have hAB2 : spAlpha1 n * spBeta1 n ^ 2 = spBeta1 n ^ 2 * spAlpha1 n := by
    rw [spAlpha1_def, spBeta1_def, sp_mkOfSMat_pow, Sp.mkOfSMat_mul, Sp.mkOfSMat_mul,
      Sp.mkOfSMat_eq_iff]
    have hblk : smatAlpha1 n * smatBeta1 n ^ 2 = smatBeta1 n ^ 2 * smatAlpha1 n :=
      SMat.ext fun i j ↦ by
        fin_cases i; fin_cases j; simp [SMat.mul_blk, smatAlpha1, smatBeta1, sq, J2_mul_J2]
    rw [hblk]; exact SMat.congruent_refl _
  obtain ⟨lam1, halphaP⟩ := splitting_single_act n Ω (smat_single_symp n T2Mat_symp) ![1] ![0]
  obtain ⟨lam2, halphaQ⟩ := splitting_single_act n Ω (smat_single_symp n T2Mat_symp) ![0] ![1]
  obtain ⟨mu1, hbetaP⟩ := splitting_single_act n Ω (smat_single_symp n J2_symp) ![1] ![0]
  obtain ⟨mu2, hbetaQ⟩ := splitting_single_act n Ω (smat_single_symp n J2_symp) ![0] ![1]
  rw [← spAlpha1_def, (smatAlpha1_act n ![1] ![0]).1, (smatAlpha1_act n ![1] ![0]).2] at halphaP
  rw [← spAlpha1_def, (smatAlpha1_act n ![0] ![1]).1, (smatAlpha1_act n ![0] ![1]).2] at halphaQ
  rw [← spBeta1_def, (smatBeta1_act n ![1] ![0]).1, (smatBeta1_act n ![1] ![0]).2] at hbetaP
  rw [← spBeta1_def, (smatBeta1_act n ![0] ![1]).1, (smatBeta1_act n ![0] ![1]).2] at hbetaQ
  change (Ω (spAlpha1 n)).1 (singleP n).1 = lam1.1 • (singleP n).1 at halphaP
  have halphaQ' : (Ω (spAlpha1 n)).1 (singleQ n).1 = lam2.1 • (singleP n * singleQ n).1 := by
    rw [singleP_mul_singleQ]; simpa [singleQ] using halphaQ
  have hbetaP' : (Ω (spBeta1 n)).1 (singleP n).1 = mu1.1 • ((singleQ n)⁻¹).1 := by
    simpa [singleP, singleQ_inv] using hbetaP
  have hbetaQ' : (Ω (spBeta1 n)).1 (singleQ n).1 = mu2.1 • (singleP n).1 := by
    simpa [singleQ, singleP] using hbetaQ
  have hactB2 : ∀ X, (Ω (spBeta1 n ^ 2)).1 X = (Ω (spBeta1 n)).1 ((Ω (spBeta1 n)).1 X) :=
    fun X ↦ by rw [sq, map_mul]; rfl
  have hbeta2P : (Ω (spBeta1 n ^ 2)).1 (singleP n).1 =
      (mu1 * mu2⁻¹).1 • ((singleP n)⁻¹).1 := by
    rw [hactB2, hbetaP', projClifford_smul, projClifford_apply_inv_of_eq _ hbetaQ', smul_smul,
      ← Submonoid.coe_mul]
  have hbeta2Q : (Ω (spBeta1 n ^ 2)).1 (singleQ n).1 =
      (mu1 * mu2).1 • ((singleQ n)⁻¹).1 := by
    rw [hactB2, hbetaQ', projClifford_smul, hbetaP', smul_smul, ← Submonoid.coe_mul, mul_comm mu2]
  have hlam1_inv : lam1⁻¹ = lam1 := by
    have hc := hcomm hAB2 (singleP n).1
    have hL : (Ω (spAlpha1 n)).1 ((Ω (spBeta1 n ^ 2)).1 (singleP n).1) =
        (mu1 * mu2⁻¹ * lam1⁻¹).1 • (weylOp ![n] ![-1] ![0]).1 := by
      rw [hbeta2P, projClifford_smul, projClifford_apply_inv_of_eq _ halphaP, smul_smul,
        ← Submonoid.coe_mul, singleP_inv]
    have hR : (Ω (spBeta1 n ^ 2)).1 ((Ω (spAlpha1 n)).1 (singleP n).1) =
        (mu1 * mu2⁻¹ * lam1).1 • (weylOp ![n] ![-1] ![0]).1 := by
      rw [halphaP, projClifford_smul, hbeta2P, smul_smul, ← Submonoid.coe_mul, mul_comm lam1,
        singleP_inv]
    exact mul_left_cancel (smul_weylOp_val_inj ![n] (hL.symm.trans (hc.trans hR)))
  have hmu_rel : mu1.1 * mu2.1⁻¹ = (lam2.1 ^ 2)⁻¹ * omega n := by
    have hc := hcomm hAB2 (singleQ n).1
    let ωU : unitary ℂ := ⟨omega n, omega_mem_unitary n⟩
    have hL : (Ω (spAlpha1 n)).1 ((Ω (spBeta1 n ^ 2)).1 (singleQ n).1) =
        (mu1 * mu2 * lam2⁻¹ * ωU).1 • (weylOp ![n] ![-1] ![-1]).1 := by
      rw [hbeta2Q, projClifford_smul, projClifford_apply_inv_of_eq _ halphaQ', mul_inv_rev,
        singleQ_inv_mul_singleP_inv, scalarUnit_mul_val, smul_smul, smul_smul,
        ← Submonoid.coe_mul, ← Submonoid.coe_mul]
    have hR : (Ω (spBeta1 n ^ 2)).1 ((Ω (spAlpha1 n)).1 (singleQ n).1) =
        (lam2 * mu1 * mu1).1 • (weylOp ![n] ![-1] ![-1]).1 := by
      rw [halphaQ', projClifford_smul, Submonoid.coe_mul, map_mul, hbeta2P, hbeta2Q,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        ← Submonoid.coe_mul _ (singleP n)⁻¹ (singleQ n)⁻¹, singleP_inv_mul_singleQ_inv]
      have hphase : lam2 * (mu1 * mu2⁻¹) * (mu1 * mu2) = lam2 * mu1 * mu1 := by
        rw [mul_assoc lam2 (mu1 * mu2⁻¹), mul_comm mu1 mu2, ← mul_assoc (mu1 * mu2⁻¹) mu2 mu1,
          mul_assoc mu1 mu2⁻¹ mu2, inv_mul_cancel, mul_one, ← mul_assoc]
      have hv := congrArg Subtype.val hphase
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢; rw [hv]
    have heqC := congrArg Subtype.val (smul_weylOp_val_inj ![n] (hL.symm.trans (hc.trans hR)))
    simp only [Submonoid.coe_mul, unitary_coe_inv, ωU] at heqC
    have hmu1 : mu1.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self mu1)
    have hmu2 : mu2.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self mu2)
    have hlam2 : lam2.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self lam2)
    calc
      mu1.1 * mu2.1⁻¹ = (lam2.1 * mu1.1 * mu1.1) * (mu1.1⁻¹ * mu2.1⁻¹ * lam2.1⁻¹) := by
        field_simp [hmu1, hmu2, hlam2]
      _ = (mu1.1 * mu2.1 * lam2.1⁻¹ * omega n) * (mu1.1⁻¹ * mu2.1⁻¹ * lam2.1⁻¹) := by rw [heqC]
      _ = (lam2.1 ^ 2)⁻¹ * omega n := by field_simp [hmu1, hmu2, hlam2]
  have halpha_pow : ∀ t : ℕ, (Ω (spAlpha1 n ^ t)).1 (singleQ n).1 =
      (lam2 ^ t * lam1 ^ ∑ ℓ ∈ Finset.range t, ℓ).1 • (singleP n ^ t * singleQ n).1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : (Ω (spAlpha1 n ^ (t + 1))).1 (singleQ n).1 =
          (Ω (spAlpha1 n)).1 ((Ω (spAlpha1 n ^ t)).1 (singleQ n).1) := by
        rw [pow_succ', map_mul]; rfl
      rw [hstep, ih, projClifford_smul, Submonoid.coe_mul _ (singleP n ^ t), map_mul,
        projClifford_apply_pow_of_eq _ halphaP t, halphaQ', smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_smul, ← Submonoid.coe_mul _ (singleP n ^ t) (singleP n * singleQ n),
        ← mul_assoc (singleP n ^ t), ← pow_succ, Finset.sum_range_succ]
      have hph : (lam2 ^ t * lam1 ^ ∑ ℓ ∈ Finset.range t, ℓ) * (lam1 ^ t * lam2) =
          lam2 ^ (t + 1) * lam1 ^ (∑ ℓ ∈ Finset.range t, ℓ + t) := by
        apply Subtype.ext; simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
        rw [pow_succ, pow_add]; ring
      have hv := congrArg Subtype.val hph
      simp only [Submonoid.coe_mul, mul_assoc] at hv ⊢; rw [hv]
  have hlam2_pow_n : lam2 ^ n = 1 := by
    have hqn := halpha_pow n
    have hA1 : Ω (spAlpha1 n ^ n) = 1 := by rw [spAlpha1_pow_n, map_one]
    have hsum_n : ∑ ℓ ∈ Finset.range n, ℓ = Nat.choose n 2 :=
      (Finset.sum_range_id n).trans (Nat.choose_two_right n).symm
    rw [hA1, OneMemClass.coe_one, MulAut.one_apply, singleP_pow_n, one_mul, hsum_n] at hqn
    have hqn' : (1 : unitary ℂ).1 • (weylOp ![n] ![0] ![1]).1 =
        (lam2 ^ n * lam1 ^ Nat.choose n 2).1 • (weylOp ![n] ![0] ![1]).1 := by
      simpa [singleQ] using hqn
    have hprod : lam2 ^ n * lam1 ^ Nat.choose n 2 = 1 := (smul_weylOp_val_inj ![n] hqn').symm
    have hlam1_sq : lam1 ^ 2 = 1 := by
      calc lam1 ^ 2 = lam1⁻¹ * lam1 := by rw [sq, hlam1_inv]
      _ = 1 := inv_mul_cancel lam1
    rcases even_choose_two_of_four_dvd hn with ⟨m, hm⟩
    have hlam1_ch : lam1 ^ Nat.choose n 2 = 1 := by
      rw [hm, ← two_mul, pow_mul, hlam1_sq, one_pow]
    rwa [hlam1_ch, mul_one] at hprod
  let r : ℕ := n / 2
  have hn_pos : 0 < n := NeZero.pos n
  have h2r : 2 * r = n := Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 4) hn)
  have hr_nz : NeZero r := ⟨by omega⟩
  have hlam2_2r : lam2.1 ^ (2 * r) = 1 := by
    rw [h2r]; simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val hlam2_pow_n
  have hmu_r : (mu1 * mu2⁻¹) ^ r = negOneU := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, Submonoid.coe_mul, unitary_coe_inv, hmu_rel, mul_pow,
      inv_pow, ← pow_mul, hlam2_2r, inv_one, one_mul, ← h2r, omega_two_mul_pow r]
    rfl
  have hPr_inv' : (singleP n)⁻¹ ^ r = singleP n ^ r := by
    rw [inv_pow]
    exact inv_eq_self_of_sq_eq_one (by rw [← pow_mul, mul_comm r 2, h2r, singleP_pow_n])
  have hQr_inv' : (singleQ n)⁻¹ ^ r = singleQ n ^ r := by
    rw [inv_pow]
    exact inv_eq_self_of_sq_eq_one (by rw [← pow_mul, mul_comm r 2, h2r, singleQ_pow_n])
  have hb2_Pr : (Ω (spBeta1 n ^ 2)).1 (singleP n ^ r).1 = negOneU.1 • (singleP n ^ r).1 := by
    rw [projClifford_apply_pow_of_eq _ hbeta2P r, hmu_r, hPr_inv']
  have hmu12_r : (mu1 * mu2) ^ r = negOneU := by
    have hbb2 : spBeta1 n * spBeta1 n ^ 2 = spBeta1 n ^ 2 * spBeta1 n := by
      rw [← pow_succ, ← pow_succ']
    have hc := hcomm hbb2 (singleP n ^ r).1
    have hL : (Ω (spBeta1 n)).1 ((Ω (spBeta1 n ^ 2)).1 (singleP n ^ r).1) =
        (negOneU * mu1 ^ r).1 • (weylOp ![n] ![0] ![(r : ℤ)]).1 := by
      rw [hb2_Pr, projClifford_smul, projClifford_apply_pow_of_eq _ hbetaP' r, hQr_inv',
        smul_smul, ← Submonoid.coe_mul, singleQ_pow]
    have hR : (Ω (spBeta1 n ^ 2)).1 ((Ω (spBeta1 n)).1 (singleP n ^ r).1) =
        (mu1 ^ r * (mu1 * mu2) ^ r).1 • (weylOp ![n] ![0] ![(r : ℤ)]).1 := by
      rw [projClifford_apply_pow_of_eq _ hbetaP' r, hQr_inv', projClifford_smul,
        projClifford_apply_pow_of_eq _ hbeta2Q r, hQr_inv', smul_smul, ← Submonoid.coe_mul,
        singleQ_pow]
    have heq := smul_weylOp_val_inj ![n] (hL.symm.trans (hc.trans hR))
    rw [mul_comm negOneU (mu1 ^ r)] at heq
    exact (mul_left_cancel heq).symm
  have hb2_Qr : (Ω (spBeta1 n ^ 2)).1 (singleQ n ^ r).1 = negOneU.1 • (singleQ n ^ r).1 := by
    rw [projClifford_apply_pow_of_eq _ hbeta2Q r, hmu12_r, hQr_inv']
  have hWrr_eq : singleP n ^ r * singleQ n ^ r = weylOp ![n] ![(r : ℤ)] ![(r : ℤ)] := by
    rw [singleP_pow, singleQ_pow]; exact weylOp_mul_single n (by simp) (by simp) (by simp)
  have hb2_Wrr : (Ω (spBeta1 n ^ 2)).1 (weylOp ![n] ![(r : ℤ)] ![(r : ℤ)]).1 =
      (weylOp ![n] ![(r : ℤ)] ![(r : ℤ)]).1 := by
    rw [← hWrr_eq, Submonoid.coe_mul, map_mul, hb2_Pr, hb2_Qr, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    have hm1 : negOneU.1 * negOneU.1 = 1 := by simp [negOneU]
    rw [hm1, one_smul]
  let z : unitary ℂ := lam2 ^ r * weylPowPhase ![n] ![1] ![1] r
  have halpha_Qr : (Ω (spAlpha1 n)).1 (singleQ n ^ r).1 =
      z.1 • (weylOp ![n] ![(r : ℤ)] ![(r : ℤ)]).1 := by
    have hpow := weylOp_pow ![n] ![1] ![1] r
    have hvec : (fun i : Fin 1 ↦ (r : ℤ) * ![1] i) = ![(r : ℤ)] := by ext i; fin_cases i; simp
    rw [hvec] at hpow
    rw [projClifford_apply_pow_of_eq _ halphaQ' r, singleP_mul_singleQ, hpow,
      scalarUnit_mul_val, smul_smul, ← Submonoid.coe_mul]
  have hc := hcomm hAB2 (singleQ n ^ r).1
  have hL : (Ω (spAlpha1 n)).1 ((Ω (spBeta1 n ^ 2)).1 (singleQ n ^ r).1) =
      (negOneU * z).1 • (weylOp ![n] ![(r : ℤ)] ![(r : ℤ)]).1 := by
    rw [hb2_Qr, projClifford_smul, halpha_Qr, smul_smul, ← Submonoid.coe_mul]
  have hR : (Ω (spBeta1 n ^ 2)).1 ((Ω (spAlpha1 n)).1 (singleQ n ^ r).1) =
      z.1 • (weylOp ![n] ![(r : ℤ)] ![(r : ℤ)]).1 := by
    rw [halpha_Qr, projClifford_smul, hb2_Wrr]
  have heq : negOneU * z = z := smul_weylOp_val_inj ![n] (hL.symm.trans (hc.trans hR))
  have hc_contra : (-1 : ℂ) = 1 :=
    congrArg Subtype.val (mul_right_cancel (heq.trans (one_mul z).symm))
  norm_num at hc_contra

/-- Linear single-qudit non-splitting: when $4 \mid n$, the single-qudit Clifford extension
$1 \to \mathcal{H}_n \to \mathcal{C}_n \to \mathrm{Sp}_{[n]} \to 1$ has no right splitting
homomorphism. -/
theorem cyclic_four_dvd_isEmpty_cliffordSplitting (n : ℕ) [NeZero n] (hn : 4 ∣ n) :
    IsEmpty (cliffordExtension ![n]).Splitting :=
  ⟨fun s ↦ (cyclic_four_dvd_isEmpty_projCliffordSplitting n hn).false
    (cliffordExtension_splitting_to_projCliffordExtension ![n] s)⟩

/-! ### Helper lemmas for Theorem 5.2 (composite systems with $4 \mid \prod_i d_i$) -/

private lemma two_dvd_finset_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (h : 2 ∣ ∏ i ∈ s, d i) : ∃ i ∈ s, 2 ∣ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; norm_num at h
  | insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    rcases Nat.prime_two.dvd_mul.mp h with hdi | hs
    · exact ⟨i, Finset.mem_insert_self i s, hdi⟩
    · obtain ⟨j, hj, hdj⟩ := ih hs; exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩

private lemma four_dvd_prod_cases {k : ℕ} (d : Fin k → ℕ) (h4 : 4 ∣ ∏ i, d i) :
    (∃ i₀ : Fin k, 4 ∣ d i₀) ∨
      (∃ i₀ i₁ : Fin k, i₀ ≠ i₁ ∧ d i₀ % 4 = 2 ∧ d i₁ % 4 = 2) := by
  by_cases hsingle : ∃ i₀ : Fin k, 4 ∣ d i₀
  · exact Or.inl hsingle
  · right; push Not at hsingle
    have h2 : 2 ∣ ∏ i : Fin k, d i := dvd_trans (by decide : 2 ∣ 4) h4
    obtain ⟨i₀, _, m₀, hm₀⟩ := two_dvd_finset_prod Finset.univ d h2
    have h4split : 4 ∣ d i₀ * ∏ i ∈ Finset.univ.erase i₀, d i := by
      rwa [Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)]
    have hnd0 : d i₀ % 4 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp (hsingle i₀)
    have hm₀_odd : ¬ 2 ∣ m₀ := fun ⟨t, ht⟩ ↦ hnd0 (by omega)
    have hmul2 : 2 ∣ m₀ * ∏ i ∈ Finset.univ.erase i₀, d i := by
      rw [hm₀, mul_assoc] at h4split; exact (Nat.mul_dvd_mul_iff_left two_pos).mp h4split
    have hprod2 : 2 ∣ ∏ i ∈ Finset.univ.erase i₀, d i :=
      (Nat.prime_two.dvd_mul.mp hmul2).resolve_left hm₀_odd
    obtain ⟨i₁, hi₁_mem, m₁, hm₁⟩ := two_dvd_finset_prod (Finset.univ.erase i₀) d hprod2
    have hne : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem).1.symm
    have hnd1 : d i₁ % 4 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp (hsingle i₁)
    exact ⟨i₀, i₁, hne, by omega, by omega⟩

private def piZModCongrPerm {k : ℕ} (d : Fin k → ℕ) (σ : Fin k ≃ Fin k) :
    (∀ i : Fin k, ZMod (d i)) ≃+ (∀ j : Fin k, ZMod ((d ∘ σ) j)) where
  toEquiv := (Equiv.piCongrLeft (fun i ↦ ZMod (d i)) σ).symm
  map_add' _ _ := rfl

private def piZModCongrEq {ℓ : ℕ} (d₁ d₂ : Fin ℓ → ℕ) (hd : ∀ j, d₁ j = d₂ j) :
    (∀ j : Fin ℓ, ZMod (d₁ j)) ≃+ (∀ j : Fin ℓ, ZMod (d₂ j)) :=
  AddEquiv.piCongrRight fun j ↦ hd j ▸ AddEquiv.refl (ZMod (d₁ j))

/-! ### Theorem 5.2 (`\label{main_theorem_1}`): Composite systems with $4 \mid \prod_i d_i$ -/

/-- Projective composite-system non-splitting: whenever $4 \mid \prod_{i=1}^k d_i$, the
projective Clifford exact sequence $1 \to \overline{\mathcal{H}}_d \to \overline{\mathcal{C}}_d
\to \mathrm{Sp}_d \to 1$ has no right splitting homomorphism. -/
theorem four_dvd_prod_isEmpty_projCliffordSplitting {k : ℕ} (d : Fin k → ℕ)
    [∀ i, NeZero (d i)] (h4 : 4 ∣ ∏ i, d i) :
    IsEmpty (projCliffordExtension d).Splitting := by
  refine ⟨fun s ↦ ?_⟩
  have hs : Nonempty (projCliffordExtension d).Splitting := ⟨s⟩
  rcases four_dvd_prod_cases d h4 with ⟨i₀, hi₀⟩ | ⟨i₀, i₁, hne, hm₀, hm₁⟩
  · have hk1 : 1 ≤ k := by have := i₀.isLt; omega
    let z0 : Fin k := ⟨0, hk1⟩
    let σ : Fin k ≃ Fin k := Equiv.swap z0 i₀
    have hs1 : Nonempty (projCliffordExtension ((d ∘ σ) ∘ Fin.castLE hk1)).Splitting :=
      nonempty_projClifford_splitting_castLE (d ∘ σ) hk1
        ((projCliffordExtension_nonempty_splitting_iff_of_addEquiv d (d ∘ σ)
          (piZModCongrPerm d σ)).mp hs)
    have hdeq : ∀ j : Fin 1, ((d ∘ σ) ∘ Fin.castLE hk1) j = ![d i₀] j := fun j ↦ by
      fin_cases j; change d (σ z0) = d i₀; simp [σ]
    exact ((projCliffordExtension_nonempty_splitting_iff_of_addEquiv _ ![d i₀]
      (piZModCongrEq _ _ hdeq)).mp hs1).elim
        (cyclic_four_dvd_isEmpty_projCliffordSplitting (d i₀) hi₀).false
  · have hk2 : 2 ≤ k := by by_contra hk; exact hne (Fin.ext (by omega))
    let z0 : Fin k := ⟨0, by omega⟩
    let z1 : Fin k := ⟨1, by omega⟩
    let σ₀ : Fin k ≃ Fin k := Equiv.swap z0 i₀
    have hz01 : z0 ≠ z1 := fun h ↦ by have hv := congrArg Fin.val h; simp [z0, z1] at hv
    have hne_z0 : σ₀.symm i₁ ≠ z0 := fun h ↦ hne (by simpa [σ₀] using (congrArg σ₀ h).symm)
    let σ : Fin k ≃ Fin k := (Equiv.swap z1 (σ₀.symm i₁)).trans σ₀
    have hσ0 : σ z0 = i₀ := by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hz01 hne_z0.symm, Equiv.swap_apply_left]
    have hσ1 : σ z1 = i₁ := by
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
    have hs2 : Nonempty (projCliffordExtension ((d ∘ σ) ∘ Fin.castLE hk2)).Splitting :=
      nonempty_projClifford_splitting_castLE (d ∘ σ) hk2
        ((projCliffordExtension_nonempty_splitting_iff_of_addEquiv d (d ∘ σ)
          (piZModCongrPerm d σ)).mp hs)
    have hdeq : ∀ j : Fin 2, ((d ∘ σ) ∘ Fin.castLE hk2) j = ![d i₀, d i₁] j := fun j ↦ by
      fin_cases j
      · change d (σ z0) = d i₀; rw [hσ0]
      · change d (σ z1) = d i₁; rw [hσ1]
    exact ((projCliffordExtension_nonempty_splitting_iff_of_addEquiv _ ![d i₀, d i₁]
      (piZModCongrEq _ _ hdeq)).mp hs2).elim
        (bipartite_two_mod_four_isEmpty_splitting hm₀ hm₁).false

/-- Linear composite-system non-splitting: whenever $4 \mid \prod_{i=1}^k d_i$, the linear
Clifford exact sequence $1 \to \mathcal{H}_d \to \mathcal{C}_d \to \mathrm{Sp}_d \to 1$ has no
right splitting homomorphism. -/
theorem four_dvd_prod_isEmpty_cliffordSplitting {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h4 : 4 ∣ ∏ i, d i) :
    IsEmpty (cliffordExtension d).Splitting :=
  ⟨fun s ↦ (four_dvd_prod_isEmpty_projCliffordSplitting d h4).false
    (cliffordExtension_splitting_to_projCliffordExtension d s)⟩

/-- Combined composite-system non-splitting: whenever $4 \mid \prod_{i=1}^k d_i$, neither the
linear Clifford extension nor the projective Clifford extension admits a right splitting
homomorphism. -/
theorem four_dvd_prod_isEmpty_splittings {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (h4 : 4 ∣ ∏ i, d i) :
    IsEmpty (cliffordExtension d).Splitting ∧ IsEmpty (projCliffordExtension d).Splitting :=
  ⟨four_dvd_prod_isEmpty_cliffordSplitting d h4,
    four_dvd_prod_isEmpty_projCliffordSplitting d h4⟩

end Papers.arxiv_2606_08215
