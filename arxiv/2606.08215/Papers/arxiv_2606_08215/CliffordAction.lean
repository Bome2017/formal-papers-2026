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

public import Papers.arxiv_2606_08215.ProjNormalizer
public import Papers.arxiv_2606_08215.SymplecticGroup
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Action of the Composite Clifford Group

This module specifies the projective symplectic action `IsSympAction` of unitary automorphisms
on composite Weyl operators and constructs the canonical homomorphism
$\overline{\pi} : \overline{\mathcal{C}}_d \to^* \mathrm{Sp}_d$ of Theorem 2.2
(`\label{theorem_1}`) of `arXiv:2606.08215v1`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».IsSympAction`: projective action specification
  $\varphi(W(a, b)) \sim W(\mathbb{H}(a, b))$ for $\varphi \in \overline{\mathcal{C}}_d$ and
  $[\mathbb{H}] \in \mathrm{Sp}_d$.
* `Papers.«arxiv-2606.08215».smat_lcm_adjoint_J_mul_lcm_entry`: LCM-scaled bilinear formula for
  $\mathbb{H}^* \mathbb{J} \mathbb{H}$.
* `Papers.«arxiv-2606.08215».existsUnique_isSympAction_of_mem_projCliffordGroup`: existence
  and uniqueness of $[\mathbb{H}] \in \mathrm{Sp}_d$ representing
  $\varphi \in \overline{\mathcal{C}}_d$.
* `Papers.«arxiv-2606.08215».projCliffordToSp`: the symplectic homomorphism
  $\overline{\pi} : \overline{\mathcal{C}}_d \to^* \mathrm{Sp}_d$.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 262–273): existence, uniqueness, and homomorphism
  parts of Theorem 2.2 (`\label{theorem_1}`).
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Symplectic action specification and $\overline{\pi} : \overline{\mathcal{C}}_d \to^*
\mathrm{Sp}_d$ -/

/-- Projective symplectic action relation: an automorphism $\varphi$ induces $[\mathbb{H}] \in
\mathrm{Sp}_d$ iff for every representative $\mathbb{H}$ of $[\mathbb{H}]$ and every $(a, b)$,
$\varphi(W(a, b)) = \lambda W(\mathbb{H}(a, b))$ for some phase $\lambda \in \mathrm{U}(1)$. -/
def IsSympAction {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : MulAut (Matrix (MultiIdx d) (MultiIdx d) ℂ)) (h : Sp d) : Prop :=
  ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ, ∃ z : unitary ℂ,
    φ (weylOp d a b).1 = (scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b)).1

/-- Unfolding lemma for `IsSympAction`. -/
theorem isSympAction_def {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : MulAut (Matrix (MultiIdx d) (MultiIdx d) ℂ)) (h : Sp d) :
    IsSympAction d φ h ↔
      ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ, ∃ z : unitary ℂ,
        φ (weylOp d a b).1 =
          (scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b)).1 := by rfl

/-- Checking `IsSympAction` on a single representative `H` of `h.val` suffices. -/
theorem isSympAction_of_rep {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    {φ : MulAut (Matrix (MultiIdx d) (MultiIdx d) ℂ)} {h : Sp d} {H : SMat d}
    (hH : SQuot.mk d H = h.val)
    (hact : ∀ a b : Fin k → ℤ, ∃ z : unitary ℂ,
      φ (weylOp d a b).1 = (scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b)).1) :
    IsSympAction d φ h := by
  intro H' hH' a b
  have hcongr : H'.Congruent H := (SQuot.mk_eq_iff H' H).mp (hH'.trans hH.symm)
  obtain ⟨z, hz⟩ := hact a b
  refine ⟨z, ?_⟩
  rw [hz]
  have heq := weylOp_congr d
    (a₁ := H'.actFst a b) (b₁ := H'.actSnd a b)
    (a₂ := H.actFst a b) (b₂ := H.actSnd a b)
    (fun i ↦ SMat.actFst_congruent hcongr (fun j ↦ ⟨rfl, rfl⟩) i)
    (fun i ↦ SMat.actSnd_congruent hcongr (fun j ↦ ⟨rfl, rfl⟩) i)
  rw [heq]

/-- Projective scalar characterization of `IsSympAction` matching `Ad_U(W(a, b)) ~ W(H(a, b))`
for `U ∈ cliffordGroup d`. -/
theorem isSympAction_adUnit_iff_projective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : Matrix.unitaryGroup (MultiIdx d) ℂ) (h : Sp d) :
    IsSympAction d (adUnit U) h ↔
      ∀ H : SMat d, SQuot.mk d H = h.val → ∀ a b : Fin k → ℤ, ∃ c : ℂ, c ≠ 0 ∧
        adUnit U (weylOp d a b).1 = c • (weylOp d (H.actFst a b) (H.actSnd a b)).1 := by
  constructor
  · intro hs H hH a b
    obtain ⟨z, hz⟩ := hs H hH a b
    refine ⟨z.1, right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self z), ?_⟩
    simpa [Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul] using hz
  · intro hs H hH a b
    obtain ⟨c, _, hc⟩ := hs H hH a b
    have hunit1 : (adUnit U (weylOp d a b).1)ᴴ * adUnit U (weylOp d a b).1 = 1 := by
      have hmem : adUnit U (weylOp d a b).1 = (U * weylOp d a b * U⁻¹).1 := by
        simp [adUnit_apply, Submonoid.coe_mul]
      rw [hmem, ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
    rw [hc, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self] at hunit1
    have h00 : star c * c = 1 := by
      simpa [RCLike.star_def, Matrix.smul_apply] using congr_fun (congr_fun hunit1 0) 0
    have hc_mem : c ∈ unitary ℂ := Unitary.mem_iff_star_mul_self.mpr h00
    refine ⟨⟨c, hc_mem⟩, ?_⟩
    simpa [Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul] using hc

private lemma dvd_div_gcd_of_mul_dvd {a b : ℕ} (ha : 0 < a) {x : ℤ}
    (h : (a : ℤ) ∣ (b : ℤ) * x) : ((a / Nat.gcd a b : ℕ) : ℤ) ∣ x := by
  let g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : (a : ℤ) = (g : ℤ) * ((a / g : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have hgb : (b : ℤ) = (g : ℤ) * ((b / g : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  rw [hga, hgb, mul_assoc] at h
  have hdiv : ((a / g : ℕ) : ℤ) ∣ ((b / g : ℕ) : ℤ) * x :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hg_pos.ne')).mp h
  have hcop_nat : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop : IsCoprime ((a / g : ℕ) : ℤ) ((b / g : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hcop_nat
  exact hcop.dvd_of_dvd_mul_left hdiv

private lemma lcm_div_mul_div_gcd {L a b : ℕ} (ha : a ∣ L) (ha0 : 0 < a) :
    (L / a) * (a / Nat.gcd a b) = L / Nat.gcd a b := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha0 hg_pos)
  calc
    (L / a) * (a / Nat.gcd a b) * (a * Nat.gcd a b)
        = ((L / a) * a) * ((a / Nat.gcd a b) * Nat.gcd a b) := by ring
    _ = L * a := by
      rw [Nat.div_mul_cancel ha, Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
    _ = (L / Nat.gcd a b * Nat.gcd a b) * a := by
      rw [Nat.div_mul_cancel (dvd_trans (Nat.gcd_dvd_left a b) ha)]
    _ = L / Nat.gcd a b * (a * Nat.gcd a b) := by ring

/-- LCM-scaled entry identity for $\mathbb{H}^* \mathbb{J} \mathbb{H}$ in
$\mathrm{M}_{2k}(\mathbb{Z})$. -/
theorem smat_lcm_adjoint_J_mul_lcm_entry {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (H : SMat d)
    (i l : Fin k) (α β : Fin 2) :
    ((Finset.univ.lcm d / d i : ℕ) : ℤ) * (H.adjoint * SMat.J d * H).toMatrix (i, α) (l, β) =
      ∑ r : Fin k, ((Finset.univ.lcm d / d r : ℕ) : ℤ) *
        (H.toMatrix (r, 0) (i, α) * H.toMatrix (r, 1) (l, β) -
          H.toMatrix (r, 1) (i, α) * H.toMatrix (r, 0) (l, β)) := by
  let L : ℕ := Finset.univ.lcm d
  have hscale : ∀ (r : Fin k) (ρ : Fin 2),
      ((L / d i : ℕ) : ℤ) * H.adjoint.toMatrix (i, α) (r, ρ) =
        ((L / d r : ℕ) : ℤ) * H.toMatrix (r, ρ) (i, α) := by
    intro r ρ
    simp only [SMat.toMatrix_apply, SMat.adjoint_blk, Matrix.transpose_apply]
    have hL_i : ((L / d i : ℕ) : ℤ) * ((d i / Nat.gcd (d i) (d r) : ℕ) : ℤ) =
        ((L / Nat.gcd (d i) (d r) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, lcm_div_mul_div_gcd (Finset.dvd_lcm (Finset.mem_univ i))
        (NeZero.pos (d i))]
    have hL_r : ((L / d r : ℕ) : ℤ) * ((d r / Nat.gcd (d r) (d i) : ℕ) : ℤ) =
        ((L / Nat.gcd (d i) (d r) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, lcm_div_mul_div_gcd (Finset.dvd_lcm (Finset.mem_univ r))
        (NeZero.pos (d r)), Nat.gcd_comm]
    calc
      ((L / d i : ℕ) : ℤ) * (((d i / Nat.gcd (d i) (d r) : ℕ) : ℤ) * H.blk r i ρ α)
          = (((L / d i : ℕ) : ℤ) * ((d i / Nat.gcd (d i) (d r) : ℕ) : ℤ)) * H.blk r i ρ α := by
        ring
      _ = ((L / Nat.gcd (d i) (d r) : ℕ) : ℤ) * H.blk r i ρ α := by rw [hL_i]
      _ = (((L / d r : ℕ) : ℤ) * ((d r / Nat.gcd (d r) (d i) : ℕ) : ℤ)) * H.blk r i ρ α := by
        rw [hL_r]
      _ = ((L / d r : ℕ) : ℤ) * (((d r / Nat.gcd (d r) (d i) : ℕ) : ℤ) * H.blk r i ρ α) := by
        ring
  rw [SMat.toMatrix_mul, SMat.toMatrix_mul, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Fin.sum_univ_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hJ00 : (SMat.J d).toMatrix (r, 0) (r, 0) = 0 := by simp [SMat.toMatrix_apply, SMat.J_blk]
  have hJ01 : (SMat.J d).toMatrix (r, 0) (r, 1) = 1 := by
    simp [SMat.toMatrix_apply, SMat.J_blk, Nat.div_self (NeZero.pos (d r))]
  have hJ10 : (SMat.J d).toMatrix (r, 1) (r, 0) = -1 := by
    simp [SMat.toMatrix_apply, SMat.J_blk, Nat.div_self (NeZero.pos (d r))]
  have hJ11 : (SMat.J d).toMatrix (r, 1) (r, 1) = 0 := by simp [SMat.toMatrix_apply, SMat.J_blk]
  have hJne0 : ∀ r' : Fin k, r' ≠ r → ∀ ρ τ : Fin 2, (SMat.J d).toMatrix (r', ρ) (r, τ) = 0 := by
    intro r' hr' ρ τ
    simp [SMat.toMatrix_apply, SMat.J_blk, hr']
  have hrsum0 : (∑ x : Fin k,
        (H.adjoint.toMatrix (i, α) (x, 0) * (SMat.J d).toMatrix (x, 0) (r, 0) +
          H.adjoint.toMatrix (i, α) (x, 1) * (SMat.J d).toMatrix (x, 1) (r, 0))) =
      -H.adjoint.toMatrix (i, α) (r, 1) := by
    rw [Finset.sum_eq_single r]
    · simp [hJ00, hJ10]
    · intro r' _ hr'
      simp [hJne0 r' hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hrsum1 : (∑ x : Fin k,
        (H.adjoint.toMatrix (i, α) (x, 0) * (SMat.J d).toMatrix (x, 0) (r, 1) +
          H.adjoint.toMatrix (i, α) (x, 1) * (SMat.J d).toMatrix (x, 1) (r, 1))) =
      H.adjoint.toMatrix (i, α) (r, 0) := by
    rw [Finset.sum_eq_single r]
    · simp [hJ01, hJ11]
    · intro r' _ hr'
      simp [hJne0 r' hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hrsum0, hrsum1]
  calc
    ((L / d i : ℕ) : ℤ) * (-H.adjoint.toMatrix (i, α) (r, 1) * H.toMatrix (r, 0) (l, β) +
        H.adjoint.toMatrix (i, α) (r, 0) * H.toMatrix (r, 1) (l, β))
        = (((L / d i : ℕ) : ℤ) * H.adjoint.toMatrix (i, α) (r, 0)) * H.toMatrix (r, 1) (l, β) -
          (((L / d i : ℕ) : ℤ) * H.adjoint.toMatrix (i, α) (r, 1)) * H.toMatrix (r, 0) (l, β) := by
      ring
    _ = ((L / d r : ℕ) : ℤ) * H.toMatrix (r, 0) (i, α) * H.toMatrix (r, 1) (l, β) -
          ((L / d r : ℕ) : ℤ) * H.toMatrix (r, 1) (i, α) * H.toMatrix (r, 0) (l, β) := by
      rw [hscale r 0, hscale r 1]
    _ = ((L / d r : ℕ) : ℤ) *
          (H.toMatrix (r, 0) (i, α) * H.toMatrix (r, 1) (l, β) -
            H.toMatrix (r, 1) (i, α) * H.toMatrix (r, 0) (l, β)) := by
      ring

private lemma prod_zpow_fin {k : ℕ} (a : ℂ) (ha : a ≠ 0) (f : Fin k → ℤ) :
    (∏ r : Fin k, a ^ f r) = a ^ (∑ r : Fin k, f r) := by
  have h : ∀ s : Finset (Fin k), (∏ r ∈ s, a ^ f r) = a ^ (∑ r ∈ s, f r) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert r s hr ih => rw [Finset.prod_insert hr, Finset.sum_insert hr, zpow_add₀ ha, ih]
  exact h Finset.univ

private lemma smat_symp_of_comm_eq {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (H : SMat d)
    (hcomm : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
      (∏ i, (omega (d i)) ^ ((H.actFst a₂ b₂ i) * (H.actSnd a₁ b₁ i) -
          (H.actFst a₁ b₁ i) * (H.actSnd a₂ b₂ i))) =
        ∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i)) :
    (H.adjoint * SMat.J d * H).Congruent (SMat.J d) := by
  rw [SMat.congruent_iff_lcm]
  dsimp only
  intro i l α β
  set L : ℕ := Finset.univ.lcm d
  have hL_ne : L ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨r, _, hr⟩
    exact NeZero.ne (d r) hr
  have hL_nz : NeZero L := ⟨hL_ne⟩
  have homega_div : ∀ r : Fin k, omega (d r) = (omega L) ^ (L / d r) := fun r ↦
    (omega_div_pow (Finset.dvd_lcm (Finset.mem_univ r)) hL_ne).symm
  have hdvd_diff : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
      (L : ℤ) ∣ ((∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r)) -
        (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r))) := by
    intro a₁ b₁ a₂ b₂
    rw [← @omega_zpow_eq_one_iff L hL_nz]
    have hLHS : (omega L) ^ (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₂ b₂ r * H.actSnd a₁ b₁ r - H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r)) =
        (omega L) ^ (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₂ r * b₁ r - a₁ r * b₂ r)) := by
      have h1 := hcomm a₁ b₁ a₂ b₂
      simp_rw [homega_div, ← zpow_natCast, ← zpow_mul, prod_zpow_fin (omega L) (omega_ne_zero L)]
        at h1
      exact h1
    have hinv := congrArg Inv.inv hLHS
    rw [← zpow_neg, ← zpow_neg] at hinv
    have heq : (omega L) ^ (∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
          (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r)) =
        (omega L) ^ (∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)) := by
      have hh1 : -(∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
            (H.actFst a₂ b₂ r * H.actSnd a₁ b₁ r - H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r)) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
            (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hh2 : -(∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₂ r * b₁ r - a₁ r * b₂ r)) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rwa [hh1, hh2] at hinv
    rw [zpow_sub₀ (omega_ne_zero L), div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne_zero L))]
    exact heq
  let a₁ : Fin k → ℤ := if α = 0 then Pi.single i 1 else 0
  let b₁ : Fin k → ℤ := if α = 1 then Pi.single i 1 else 0
  let a₂ : Fin k → ℤ := if β = 0 then Pi.single l 1 else 0
  let b₂ : Fin k → ℤ := if β = 1 then Pi.single l 1 else 0
  have hact1 : ∀ r : Fin k,
      H.actFst a₁ b₁ r = H.toMatrix (r, 0) (i, α) ∧
      H.actSnd a₁ b₁ r = H.toMatrix (r, 1) (i, α) := by
    intro r
    fin_cases α
    · have ha1 : a₁ = Pi.single i 1 := by simp [a₁]
      have hb1 : b₁ = 0 := by simp [b₁]
      rw [ha1, hb1]
      simp [SMat.actFst_apply, SMat.actSnd_apply, Pi.single_apply, Finset.sum_ite_eq']
    · have ha1 : a₁ = 0 := by simp [a₁]
      have hb1 : b₁ = Pi.single i 1 := by simp [b₁]
      rw [ha1, hb1]
      simp [SMat.actFst_apply, SMat.actSnd_apply, Pi.single_apply, Finset.sum_ite_eq']
  have hact2 : ∀ r : Fin k,
      H.actFst a₂ b₂ r = H.toMatrix (r, 0) (l, β) ∧
      H.actSnd a₂ b₂ r = H.toMatrix (r, 1) (l, β) := by
    intro r
    fin_cases β
    · have ha2 : a₂ = Pi.single l 1 := by simp [a₂]
      have hb2 : b₂ = 0 := by simp [b₂]
      rw [ha2, hb2]
      simp [SMat.actFst_apply, SMat.actSnd_apply, Pi.single_apply, Finset.sum_ite_eq']
    · have ha2 : a₂ = 0 := by simp [a₂]
      have hb2 : b₂ = Pi.single l 1 := by simp [b₂]
      rw [ha2, hb2]
      simp [SMat.actFst_apply, SMat.actSnd_apply, Pi.single_apply, Finset.sum_ite_eq']
  have hLHS_eq : ((L / d i : ℕ) : ℤ) * (H.adjoint * SMat.J d * H).toMatrix (i, α) (l, β) =
      ∑ r : Fin k, ((L / d r : ℕ) : ℤ) *
        (H.actFst a₁ b₁ r * H.actSnd a₂ b₂ r - H.actSnd a₁ b₁ r * H.actFst a₂ b₂ r) := by
    rw [smat_lcm_adjoint_J_mul_lcm_entry d H i l α β]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(hact1 r).1, (hact1 r).2, (hact2 r).1, (hact2 r).2]
  have hRHS_eq : ((L / d i : ℕ) : ℤ) * (SMat.J d).toMatrix (i, α) (l, β) =
      ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r) := by
    by_cases hil : i = l
    · subst hil
      fin_cases α <;> fin_cases β
      · change ((L / d i : ℕ) : ℤ) * (SMat.J d).toMatrix (i, 0) (i, 0) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)
        have hb1 : b₁ = 0 := by simp [b₁]
        have hb2 : b₂ = 0 := by simp [b₂]
        have hJ00 : (SMat.J d).toMatrix (i, 0) (i, 0) = 0 := by
          simp [SMat.toMatrix_apply, SMat.J_blk]
        rw [hJ00, hb1, hb2]
        simp
      · change ((L / d i : ℕ) : ℤ) * (SMat.J d).toMatrix (i, 0) (i, 1) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)
        have ha1 : a₁ = Pi.single i 1 := by simp [a₁]
        have hb1 : b₁ = 0 := by simp [b₁]
        have ha2 : a₂ = 0 := by simp [a₂]
        have hb2 : b₂ = Pi.single i 1 := by simp [b₂]
        have hJ01 : (SMat.J d).toMatrix (i, 0) (i, 1) = 1 := by
          simp [SMat.toMatrix_apply, SMat.J_blk, Nat.div_self (NeZero.pos (d i))]
        rw [hJ01, mul_one, ha1, hb1, ha2, hb2]
        symm
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          simp [hri]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · change ((L / d i : ℕ) : ℤ) * (SMat.J d).toMatrix (i, 1) (i, 0) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)
        have ha1 : a₁ = 0 := by simp [a₁]
        have hb1 : b₁ = Pi.single i 1 := by simp [b₁]
        have ha2 : a₂ = Pi.single i 1 := by simp [a₂]
        have hb2 : b₂ = 0 := by simp [b₂]
        have hJ10 : (SMat.J d).toMatrix (i, 1) (i, 0) = -1 := by
          simp [SMat.toMatrix_apply, SMat.J_blk, Nat.div_self (NeZero.pos (d i))]
        rw [hJ10, mul_neg, mul_one, ha1, hb1, ha2, hb2]
        symm
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          simp [hri]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · change ((L / d i : ℕ) : ℤ) * (SMat.J d).toMatrix (i, 1) (i, 1) =
          ∑ r : Fin k, ((L / d r : ℕ) : ℤ) * (a₁ r * b₂ r - b₁ r * a₂ r)
        have ha1 : a₁ = 0 := by simp [a₁]
        have ha2 : a₂ = 0 := by simp [a₂]
        have hJ11 : (SMat.J d).toMatrix (i, 1) (i, 1) = 0 := by
          simp [SMat.toMatrix_apply, SMat.J_blk]
        rw [hJ11, ha1, ha2]
        simp
    · have hJne : (SMat.J d).toMatrix (i, α) (l, β) = 0 := by
        simp [SMat.toMatrix_apply, SMat.J_blk, hil]
      rw [hJne, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h1 : a₁ r * b₂ r = 0 := by
        by_cases hri : r = i
        · subst hri; dsimp only [a₁, b₂]; split_ifs <;> simp [hil]
        · dsimp only [a₁, b₂]; split_ifs <;> simp [hri]
      have h2 : b₁ r * a₂ r = 0 := by
        by_cases hri : r = i
        · subst hri; dsimp only [b₁, a₂]; split_ifs <;> simp [hil]
        · dsimp only [b₁, a₂]; split_ifs <;> simp [hri]
      rw [h1, h2, sub_zero, mul_zero]
  rw [mul_sub, hLHS_eq, hRHS_eq]
  exact hdvd_diff a₁ b₁ a₂ b₂

private lemma scalarUnit_mul_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₁ z₂ : unitary ℂ) (A B : Matrix.unitaryGroup ι ℂ) :
    (scalarUnit ι z₁ * A) * (scalarUnit ι z₂ * B) = scalarUnit ι (z₁ * z₂) * (A * B) := by
  calc
    (scalarUnit ι z₁ * A) * (scalarUnit ι z₂ * B)
        = scalarUnit ι z₁ * (A * scalarUnit ι z₂) * B := by simp only [mul_assoc]
    _ = scalarUnit ι z₁ * (scalarUnit ι z₂ * A) * B := by rw [← scalarUnit_comm ι z₂ A]
    _ = scalarUnit ι (z₁ * z₂) * (A * B) := by
      rw [mul_assoc (scalarUnit ι z₁), mul_assoc (scalarUnit ι z₂),
        ← mul_assoc (scalarUnit ι z₁) (scalarUnit ι z₂), scalarUnit_mul]

/-- Existence and uniqueness of the symplectic representative $[\mathbb{H}] \in \mathrm{Sp}_d$
for any $\varphi \in \overline{\mathcal{C}}_d$ (Theorem 2.2 / `\label{theorem_1}`). -/
theorem existsUnique_isSympAction_of_mem_projCliffordGroup {k : ℕ} (d : Fin k → ℕ)
    [∀ i, NeZero (d i)] {φ : MulAut (Matrix (MultiIdx d) (MultiIdx d) ℂ)}
    (hφ : φ ∈ projCliffordGroup d) :
    ∃! h : Sp d, IsSympAction d φ h := by
  rcases (mem_projCliffordGroup_iff d φ).mp hφ with ⟨U, hU, rfl⟩
  let e : Fin k → Fin k → ℤ := fun j ↦ Pi.single j 1
  have hexP : ∀ j : Fin k, ∃ (z : unitary ℂ) (u v : Fin k → ℤ),
      U * weylOp d (e j) 0 * U⁻¹ = scalarUnit (MultiIdx d) z * weylOp d u v ∧
      (∀ i, ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) ∣ u i) ∧
      (∀ i, ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) ∣ v i) := by
    intro j
    have hmem : U * weylOp d (e j) 0 * U⁻¹ ∈ heisenbergGroup d :=
      ((mem_cliffordGroup_iff d U).mp hU (weylOp d (e j) 0)).mp (weylOp_mem_heisenbergGroup d _ _)
    rcases (mem_heisenbergGroup_iff d _).mp hmem with ⟨z, u, v, huv⟩
    refine ⟨z, u, v, huv, ?_, ?_⟩
    · have hpow : (scalarUnit (MultiIdx d) z * weylOp d u v) ^ (d j) = 1 := by
        rw [← huv, conj_pow, (weylOp_basis_pow_card d j).1, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, weylOp_pow, ← mul_assoc, scalarUnit_mul] at hpow
      have h1 : (1 : Matrix.unitaryGroup (MultiIdx d) ℂ) =
          scalarUnit (MultiIdx d) 1 * weylOp d 0 0 := by simp
      rw [h1, scalarUnit_mul_weylOp_eq_iff] at hpow
      intro i
      have hzero : (((d j : ℤ) * u i : ℤ) : ZMod (d i)) = 0 := by
        simpa using (hpow.2 i).1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
      exact dvd_div_gcd_of_mul_dvd (NeZero.pos (d i)) hzero
    · have hpow : (scalarUnit (MultiIdx d) z * weylOp d u v) ^ (d j) = 1 := by
        rw [← huv, conj_pow, (weylOp_basis_pow_card d j).1, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, weylOp_pow, ← mul_assoc, scalarUnit_mul] at hpow
      have h1 : (1 : Matrix.unitaryGroup (MultiIdx d) ℂ) =
          scalarUnit (MultiIdx d) 1 * weylOp d 0 0 := by simp
      rw [h1, scalarUnit_mul_weylOp_eq_iff] at hpow
      intro i
      have hzero : (((d j : ℤ) * v i : ℤ) : ZMod (d i)) = 0 := by
        simpa using (hpow.2 i).2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
      exact dvd_div_gcd_of_mul_dvd (NeZero.pos (d i)) hzero
  have hexQ : ∀ j : Fin k, ∃ (z : unitary ℂ) (u v : Fin k → ℤ),
      U * weylOp d 0 (e j) * U⁻¹ = scalarUnit (MultiIdx d) z * weylOp d u v ∧
      (∀ i, ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) ∣ u i) ∧
      (∀ i, ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ) ∣ v i) := by
    intro j
    have hmem : U * weylOp d 0 (e j) * U⁻¹ ∈ heisenbergGroup d :=
      ((mem_cliffordGroup_iff d U).mp hU (weylOp d 0 (e j))).mp (weylOp_mem_heisenbergGroup d _ _)
    rcases (mem_heisenbergGroup_iff d _).mp hmem with ⟨z, u, v, huv⟩
    refine ⟨z, u, v, huv, ?_, ?_⟩
    · have hpow : (scalarUnit (MultiIdx d) z * weylOp d u v) ^ (d j) = 1 := by
        rw [← huv, conj_pow, (weylOp_basis_pow_card d j).2, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, weylOp_pow, ← mul_assoc, scalarUnit_mul] at hpow
      have h1 : (1 : Matrix.unitaryGroup (MultiIdx d) ℂ) =
          scalarUnit (MultiIdx d) 1 * weylOp d 0 0 := by simp
      rw [h1, scalarUnit_mul_weylOp_eq_iff] at hpow
      intro i
      have hzero : (((d j : ℤ) * u i : ℤ) : ZMod (d i)) = 0 := by
        simpa using (hpow.2 i).1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
      exact dvd_div_gcd_of_mul_dvd (NeZero.pos (d i)) hzero
    · have hpow : (scalarUnit (MultiIdx d) z * weylOp d u v) ^ (d j) = 1 := by
        rw [← huv, conj_pow, (weylOp_basis_pow_card d j).2, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, weylOp_pow, ← mul_assoc, scalarUnit_mul] at hpow
      have h1 : (1 : Matrix.unitaryGroup (MultiIdx d) ℂ) =
          scalarUnit (MultiIdx d) 1 * weylOp d 0 0 := by simp
      rw [h1, scalarUnit_mul_weylOp_eq_iff] at hpow
      intro i
      have hzero : (((d j : ℤ) * v i : ℤ) : ZMod (d i)) = 0 := by
        simpa using (hpow.2 i).2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
      exact dvd_div_gcd_of_mul_dvd (NeZero.pos (d i)) hzero
  choose zP uP vP hP_eq hP_du hP_dv using hexP
  choose zQ uQ vQ hQ_eq hQ_du hQ_dv using hexQ
  let H : SMat d :=
    { blk := fun i j ↦
        let s : ℤ := ((d i / Nat.gcd (d i) (d j) : ℕ) : ℤ)
        Matrix.of ![![uP j i / s, uQ j i / s], ![vP j i / s, vQ j i / s]] }
  have hH_colP : ∀ j : Fin k, H.actFst (e j) 0 = uP j ∧ H.actSnd (e j) 0 = vP j := by
    intro j
    constructor <;> ext i
    · simp only [SMat.actFst_apply, Pi.zero_apply, mul_zero, add_zero, e, Pi.single_apply,
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply,
        H, Matrix.of_apply, Matrix.cons_val_zero]
      exact Int.mul_ediv_cancel' (hP_du j i)
    · simp only [SMat.actSnd_apply, Pi.zero_apply, mul_zero, add_zero, e, Pi.single_apply,
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply,
        H, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Int.mul_ediv_cancel' (hP_dv j i)
  have hH_colQ : ∀ j : Fin k, H.actFst 0 (e j) = uQ j ∧ H.actSnd 0 (e j) = vQ j := by
    intro j
    constructor <;> ext i
    · simp only [SMat.actFst_apply, Pi.zero_apply, mul_zero, zero_add, e, Pi.single_apply,
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply,
        H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Int.mul_ediv_cancel' (hQ_du j i)
    · simp only [SMat.actSnd_apply, Pi.zero_apply, mul_zero, zero_add, e, Pi.single_apply,
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SMat.toMatrix_apply,
        H, Matrix.of_apply, Matrix.cons_val_one]
      exact Int.mul_ediv_cancel' (hQ_dv j i)
  let Good : (Fin k → ℤ) → (Fin k → ℤ) → Prop := fun a b ↦
    ∃ z : unitary ℂ,
      U * weylOp d a b * U⁻¹ = scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b)
  have hGood_zero : Good 0 0 := ⟨1, by simp⟩
  have hGood_add : ∀ {a₁ b₁ a₂ b₂}, Good a₁ b₁ → Good a₂ b₂ → Good (a₁ + a₂) (b₁ + b₂) := by
    rintro a₁ b₁ a₂ b₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    let w₁ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    let w₂ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (H.actFst a₂ b₂ i * H.actSnd a₁ b₁ i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    have hw1 : weylOp d (a₁ + a₂) (b₁ + b₂) =
        scalarUnit (MultiIdx d) w₁⁻¹ * (weylOp d a₁ b₁ * weylOp d a₂ b₂) := by
      rw [weylOp_mul, ← mul_assoc, scalarUnit_mul, inv_mul_cancel, scalarUnit_one, one_mul]
    refine ⟨w₁⁻¹ * z₁ * z₂ * w₂, ?_⟩
    calc
      U * weylOp d (a₁ + a₂) (b₁ + b₂) * U⁻¹
          = U * (scalarUnit (MultiIdx d) w₁⁻¹ * (weylOp d a₁ b₁ * weylOp d a₂ b₂)) * U⁻¹ := by
        rw [hw1]
      _ = scalarUnit (MultiIdx d) w₁⁻¹ *
            ((U * weylOp d a₁ b₁ * U⁻¹) * (U * weylOp d a₂ b₂ * U⁻¹)) := by
        calc
          U * (scalarUnit (MultiIdx d) w₁⁻¹ * (weylOp d a₁ b₁ * weylOp d a₂ b₂)) * U⁻¹
              = (U * scalarUnit (MultiIdx d) w₁⁻¹) *
                  (weylOp d a₁ b₁ * weylOp d a₂ b₂ * U⁻¹) := by simp only [mul_assoc]
          _ = (scalarUnit (MultiIdx d) w₁⁻¹ * U) *
                (weylOp d a₁ b₁ * weylOp d a₂ b₂ * U⁻¹) := by
            rw [← scalarUnit_comm (MultiIdx d) w₁⁻¹ U]
          _ = scalarUnit (MultiIdx d) w₁⁻¹ *
                ((U * weylOp d a₁ b₁ * U⁻¹) * (U * weylOp d a₂ b₂ * U⁻¹)) := by
            simp only [mul_assoc, inv_mul_cancel_left]
      _ = scalarUnit (MultiIdx d) w₁⁻¹ *
            ((scalarUnit (MultiIdx d) z₁ * weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) *
             (scalarUnit (MultiIdx d) z₂ * weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂))) := by
        rw [hz₁, hz₂]
      _ = scalarUnit (MultiIdx d) (w₁⁻¹ * z₁ * z₂ * w₂) *
            weylOp d (H.actFst (a₁ + a₂) (b₁ + b₂)) (H.actSnd (a₁ + a₂) (b₁ + b₂)) := by
        rw [scalarUnit_mul_pair, weylOp_mul,
          ← mul_assoc (scalarUnit (MultiIdx d) (z₁ * z₂)), scalarUnit_mul,
          ← mul_assoc (scalarUnit (MultiIdx d) w₁⁻¹), scalarUnit_mul,
          SMat.actFst_add, SMat.actSnd_add]
        dsimp only [w₂]
        simp only [mul_assoc]
  have hGood_neg : ∀ {a b}, Good a b → Good (-a) (-b) := by
    rintro a b ⟨z, hz⟩
    let w₁ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (a i * b i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    let w₂ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (H.actFst a b i * H.actSnd a b i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    have hw1 : weylOp d (-a) (-b) = scalarUnit (MultiIdx d) w₁⁻¹ * (weylOp d a b)⁻¹ := by
      rw [weylOp_inv, ← mul_assoc, scalarUnit_mul, inv_mul_cancel, scalarUnit_one, one_mul]
    refine ⟨w₁⁻¹ * z⁻¹ * w₂, ?_⟩
    calc
      U * weylOp d (-a) (-b) * U⁻¹
          = scalarUnit (MultiIdx d) w₁⁻¹ * (U * (weylOp d a b)⁻¹ * U⁻¹) := by
        rw [hw1]
        simp only [← mul_assoc]
        rw [← scalarUnit_comm (MultiIdx d) w₁⁻¹ U]
      _ = scalarUnit (MultiIdx d) w₁⁻¹ * (U * weylOp d a b * U⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = scalarUnit (MultiIdx d) w₁⁻¹ *
            (scalarUnit (MultiIdx d) z * weylOp d (H.actFst a b) (H.actSnd a b))⁻¹ := by
        rw [hz]
      _ = scalarUnit (MultiIdx d) (w₁⁻¹ * z⁻¹ * w₂) *
            weylOp d (H.actFst (-a) (-b)) (H.actSnd (-a) (-b)) := by
        rw [mul_inv_rev, weylOp_inv, scalarUnit_inv,
          ← scalarUnit_comm (MultiIdx d) z⁻¹ (scalarUnit _ w₂ * _), ← mul_assoc,
          scalarUnit_mul, ← mul_assoc, scalarUnit_mul, SMat.actFst_neg, SMat.actSnd_neg]
  have hGood_zsmul : ∀ (m : ℤ) {a b}, Good a b →
      Good (fun i ↦ m * a i) (fun i ↦ m * b i) := by
    intro m a b hab
    have hnat : ∀ n : ℕ, Good (fun i ↦ (n : ℤ) * a i) (fun i ↦ (n : ℤ) * b i) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact hGood_zero
      | succ n ih =>
        have ha : (fun i ↦ ((n + 1 : ℕ) : ℤ) * a i) = (fun i ↦ (n : ℤ) * a i) + a := by
          ext i; simp only [Pi.add_apply]; push_cast; ring
        have hb : (fun i ↦ ((n + 1 : ℕ) : ℤ) * b i) = (fun i ↦ (n : ℤ) * b i) + b := by
          ext i; simp only [Pi.add_apply]; push_cast; ring
        rw [ha, hb]
        exact hGood_add ih hab
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm]; exact hnat m.natAbs
    · have ha : (fun i ↦ m * a i) = -(fun i ↦ (m.natAbs : ℤ) * a i) := by
        ext i; rw [hm]; simp [neg_mul]
      have hb : (fun i ↦ m * b i) = -(fun i ↦ (m.natAbs : ℤ) * b i) := by
        ext i; rw [hm]; simp [neg_mul]
      rw [ha, hb]
      exact hGood_neg (hnat m.natAbs)
  have hGood_all : ∀ a b : Fin k → ℤ, Good a b := by
    intro a b
    have hsum : ∀ s : Finset (Fin k),
        Good (fun i ↦ ∑ j ∈ s, a j * e j i) (fun i ↦ ∑ j ∈ s, b j * e j i) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact hGood_zero
      | insert j s hj ih =>
        have ha : (fun i ↦ ∑ r ∈ insert j s, a r * e r i) =
            (fun i ↦ a j * e j i) + (fun i ↦ ∑ r ∈ s, a r * e r i) := by
          ext i; simp [Finset.sum_insert hj]
        have hb : (fun i ↦ ∑ r ∈ insert j s, b r * e r i) =
            (fun i ↦ b j * e j i) + (fun i ↦ ∑ r ∈ s, b r * e r i) := by
          ext i; simp [Finset.sum_insert hj]
        rw [ha, hb]
        have hP : Good (fun i ↦ a j * e j i) 0 := by
          have h1 := hGood_zsmul (a j) ⟨zP j, by
            rw [hP_eq j, (hH_colP j).1, (hH_colP j).2]⟩
          have hz0 : (fun i ↦ a j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
          rwa [hz0] at h1
        have hQ : Good 0 (fun i ↦ b j * e j i) := by
          have h1 := hGood_zsmul (b j) ⟨zQ j, by
            rw [hQ_eq j, (hH_colQ j).1, (hH_colQ j).2]⟩
          have hz0 : (fun i ↦ b j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
          rwa [hz0] at h1
        have hPQ := hGood_add hP hQ
        simp only [add_zero, zero_add] at hPQ
        exact hGood_add hPQ ih
    have ha_univ : (fun i ↦ ∑ j : Fin k, a j * e j i) = a := by
      ext i
      simp [e, Pi.single_apply, Finset.sum_ite_eq]
    have hb_univ : (fun i ↦ ∑ j : Fin k, b j * e j i) = b := by
      ext i
      simp [e, Pi.single_apply, Finset.sum_ite_eq]
    have hu := hsum Finset.univ
    rwa [ha_univ, hb_univ] at hu
  have hcomm_eq : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
      (∏ i, (omega (d i)) ^ ((H.actFst a₂ b₂ i) * (H.actSnd a₁ b₁ i) -
          (H.actFst a₁ b₁ i) * (H.actSnd a₂ b₂ i))) =
        ∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i) := by
    intro a₁ b₁ a₂ b₂
    obtain ⟨z₁, hz₁⟩ := hGood_all a₁ b₁
    obtain ⟨z₂, hz₂⟩ := hGood_all a₂ b₂
    let c₀ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i - a₁ i * b₂ i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    let c₁ : unitary ℂ :=
      ⟨∏ i, (omega (d i)) ^ (H.actFst a₂ b₂ i * H.actSnd a₁ b₁ i -
          H.actFst a₁ b₁ i * H.actSnd a₂ b₂ i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
    have hlhs : (U * weylOp d a₁ b₁ * U⁻¹) * (U * weylOp d a₂ b₂ * U⁻¹) =
        scalarUnit (MultiIdx d) (c₀ * z₂ * z₁) *
          (weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂) *
            weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) := by
      calc
        (U * weylOp d a₁ b₁ * U⁻¹) * (U * weylOp d a₂ b₂ * U⁻¹)
            = U * (weylOp d a₁ b₁ * weylOp d a₂ b₂) * U⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left]
        _ = U * (scalarUnit (MultiIdx d) c₀ * (weylOp d a₂ b₂ * weylOp d a₁ b₁)) * U⁻¹ := by
          rw [weylOp_comm]
        _ = scalarUnit (MultiIdx d) c₀ *
              ((U * weylOp d a₂ b₂ * U⁻¹) * (U * weylOp d a₁ b₁ * U⁻¹)) := by
          calc
            U * (scalarUnit (MultiIdx d) c₀ * (weylOp d a₂ b₂ * weylOp d a₁ b₁)) * U⁻¹
                = (U * scalarUnit (MultiIdx d) c₀) *
                    (weylOp d a₂ b₂ * weylOp d a₁ b₁ * U⁻¹) := by simp only [mul_assoc]
            _ = (scalarUnit (MultiIdx d) c₀ * U) *
                  (weylOp d a₂ b₂ * weylOp d a₁ b₁ * U⁻¹) := by
              rw [← scalarUnit_comm (MultiIdx d) c₀ U]
            _ = scalarUnit (MultiIdx d) c₀ *
                  ((U * weylOp d a₂ b₂ * U⁻¹) * (U * weylOp d a₁ b₁ * U⁻¹)) := by
              simp only [mul_assoc, inv_mul_cancel_left]
        _ = scalarUnit (MultiIdx d) (c₀ * z₂ * z₁) *
              (weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂) *
                weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) := by
          rw [hz₂, hz₁, scalarUnit_mul_pair, ← mul_assoc, scalarUnit_mul, mul_assoc c₀ z₂ z₁]
    have hrhs : (U * weylOp d a₁ b₁ * U⁻¹) * (U * weylOp d a₂ b₂ * U⁻¹) =
        scalarUnit (MultiIdx d) (c₁ * z₁ * z₂) *
          (weylOp d (H.actFst a₂ b₂) (H.actSnd a₂ b₂) *
            weylOp d (H.actFst a₁ b₁) (H.actSnd a₁ b₁)) := by
      rw [hz₁, hz₂, scalarUnit_mul_pair, weylOp_comm, ← mul_assoc,
        ← scalarUnit_comm (MultiIdx d) c₁, scalarUnit_mul, mul_assoc c₁ z₁ z₂]
    have heq := hlhs.symm.trans hrhs
    have hcancel := mul_right_cancel heq
    have hsc := @scalarUnit_injective (MultiIdx d) _ _ ⟨fun _ ↦ 0⟩ _ _ hcancel
    have hcc : c₁ = c₀ := by
      apply mul_right_cancel (b := z₁ * z₂)
      calc
        c₁ * (z₁ * z₂) = c₁ * z₁ * z₂ := by rw [mul_assoc]
        _ = c₀ * z₂ * z₁ := hsc.symm
        _ = c₀ * (z₁ * z₂) := by rw [mul_assoc, mul_comm z₂ z₁]
    exact congrArg Subtype.val hcc
  have hsymp : (H.adjoint * SMat.J d * H).Congruent (SMat.J d) :=
    smat_symp_of_comm_eq d H hcomm_eq
  refine ⟨Sp.mkOfSMat H hsymp, ?_, ?_⟩
  · refine isSympAction_of_rep d (Sp.mkOfSMat_val H hsymp).symm fun a b ↦ ?_
    obtain ⟨z, hz⟩ := hGood_all a b
    exact ⟨z, by simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hz⟩
  · intro h' hh'
    rcases Sp.exists_rep h' with ⟨H', hH'_symp, rfl⟩
    rw [Sp.mkOfSMat_eq_iff, SMat.congruent_def]
    intro i j α β
    let a : Fin k → ℤ := if β = 0 then e j else 0
    let b : Fin k → ℤ := if β = 1 then e j else 0
    obtain ⟨z₁, hz₁⟩ := hGood_all a b
    obtain ⟨z₂, hz₂⟩ := hh' H' (Sp.mkOfSMat_val H' hH'_symp).symm a b
    have hU_eq : adUnit U (weylOp d a b).1 = (U * weylOp d a b * U⁻¹).1 := by
      simp [adUnit_apply, Submonoid.coe_mul]
    rw [hU_eq, hz₁] at hz₂
    have heq_unit : scalarUnit (MultiIdx d) z₁ * weylOp d (H.actFst a b) (H.actSnd a b) =
        scalarUnit (MultiIdx d) z₂ * weylOp d (H'.actFst a b) (H'.actSnd a b) := Subtype.ext hz₂
    rw [scalarUnit_mul_weylOp_eq_iff] at heq_unit
    have hact_eq := heq_unit.2 i
    have hi_col : ∀ M : SMat d,
        M.actFst a b i = M.toMatrix (i, 0) (j, β) ∧
        M.actSnd a b i = M.toMatrix (i, 1) (j, β) := by
      intro M
      fin_cases β
      · have hz01 : (0 : Fin 2) = 1 ↔ False := by decide
        simp [a, b, hz01, SMat.actFst_apply, SMat.actSnd_apply, e, Pi.single_apply,
          Finset.sum_ite_eq']
      · have hz10 : (1 : Fin 2) = 0 ↔ False := by decide
        simp [a, b, hz10, SMat.actFst_apply, SMat.actSnd_apply, e, Pi.single_apply,
          Finset.sum_ite_eq']
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    fin_cases α
    · simpa [(hi_col H').1, (hi_col H).1] using hact_eq.1.symm
    · simpa [(hi_col H').2, (hi_col H).2] using hact_eq.2.symm

/-- Canonical symplectic projection $\overline{\pi} : \overline{\mathcal{C}}_d \to^*
\mathrm{Sp}_d$ of Theorem 2.2 (`\label{theorem_1}`). -/
noncomputable def projCliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    projCliffordGroup d →* Sp d where
  toFun φ := (existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose
  map_one' := by
    refine ((existsUnique_isSympAction_of_mem_projCliffordGroup d
      (1 : projCliffordGroup d).2).choose_spec.2 1 ?_).symm
    refine isSympAction_of_rep d (H := 1) (by rw [Sp.one_val, SQuot.mk_one]) fun a b ↦ ?_
    exact ⟨1, by simp⟩
  map_mul' φ ψ := by
    have hφ : IsSympAction d φ.1
        (existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose :=
      (existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose_spec.1
    have hψ : IsSympAction d ψ.1
        (existsUnique_isSympAction_of_mem_projCliffordGroup d ψ.2).choose :=
      (existsUnique_isSympAction_of_mem_projCliffordGroup d ψ.2).choose_spec.1
    refine ((existsUnique_isSympAction_of_mem_projCliffordGroup d (φ * ψ).2).choose_spec.2
      ((existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose *
        (existsUnique_isSympAction_of_mem_projCliffordGroup d ψ.2).choose) ?_).symm
    rcases Sp.exists_rep (existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose
      with ⟨H₁, hH₁, hφ_eq⟩
    rcases Sp.exists_rep (existsUnique_isSympAction_of_mem_projCliffordGroup d ψ.2).choose
      with ⟨H₂, hH₂, hψ_eq⟩
    rw [hφ_eq, hψ_eq, Sp.mkOfSMat_mul]
    refine isSympAction_of_rep d (Sp.mkOfSMat_val _ _).symm fun a b ↦ ?_
    obtain ⟨z₂, hz₂⟩ := hψ H₂ (hψ_eq ▸ (Sp.mkOfSMat_val H₂ hH₂).symm) a b
    obtain ⟨z₁, hz₁⟩ := hφ H₁ (hφ_eq ▸ (Sp.mkOfSMat_val H₁ hH₁).symm)
      (H₂.actFst a b) (H₂.actSnd a b)
    refine ⟨z₂ * z₁, ?_⟩
    change φ.1 (ψ.1 (weylOp d a b).1) = _
    rw [hz₂]
    have hscal : (scalarUnit (MultiIdx d) z₂ *
        weylOp d (H₂.actFst a b) (H₂.actSnd a b)).1 =
        z₂.1 • (weylOp d (H₂.actFst a b) (H₂.actSnd a b)).1 := by
      simp [Submonoid.coe_mul, scalarUnit_val]
    have hscal1 : (scalarUnit (MultiIdx d) z₁ *
        weylOp d (H₁.actFst (H₂.actFst a b) (H₂.actSnd a b))
          (H₁.actSnd (H₂.actFst a b) (H₂.actSnd a b))).1 =
        z₁.1 • (weylOp d (H₁.actFst (H₂.actFst a b) (H₂.actSnd a b))
          (H₁.actSnd (H₂.actFst a b) (H₂.actSnd a b))).1 := by
      simp [Submonoid.coe_mul, scalarUnit_val]
    have hφ_smul : ∀ (c : ℂ) (X : Matrix (MultiIdx d) (MultiIdx d) ℂ),
        φ.1 (c • X) = c • φ.1 X := by
      intro c X
      rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨U, _, hU⟩
      rw [← hU]
      simp [adUnit_apply]
    rw [hscal, hφ_smul, hz₁, hscal1, smul_smul]
    simp [Submonoid.coe_mul, scalarUnit_val, SMat.actFst_mul, SMat.actSnd_mul]

/-- Characterization of `projCliffordToSp d φ` via `IsSympAction`. -/
@[simp]
theorem projCliffordToSp_eq_iff {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) (h : Sp d) :
    projCliffordToSp d φ = h ↔ IsSympAction d φ.1 h := by
  constructor
  · rintro rfl
    exact (existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose_spec.1
  · intro hh
    exact ((existsUnique_isSympAction_of_mem_projCliffordGroup d φ.2).choose_spec.2 h hh).symm

/-- Specification of `projCliffordToSp d φ`. -/
theorem projCliffordToSp_spec {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) :
    IsSympAction d φ.1 (projCliffordToSp d φ) :=
  (projCliffordToSp_eq_iff d φ _).mp rfl

end Papers.arxiv_2606_08215
