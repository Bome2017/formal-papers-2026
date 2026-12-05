module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import Papers.arxiv_2606_06403.SpinTarget

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval

/-!
# Affine Congruence Lattice, Parity Shells, and Residues (`arXiv:2606.06403`, §§2.2–2.5)

This module formalizes the affine spin congruence lattice `ℒ(p, q) ⊂ (2ℤ + 1)²`, the parity-shell
decomposition `ℒ_{k,r}^±(p, q)`, the one- and two-variable spin-Fourier congruence characters
`χ_k^±(p, q; u)` and `χ̂_k^±(p, q; u, v)`, the `v = 1` specialization and two-variable refinement,
the first-useful-level computations (including all 28 rows of Appendix A, Table 2), and the
equivariant symmetries under `q ↦ -q` and `q ↦ q⁻¹`.

## Main definitions

* `Papers.arxiv_2606_06403.inAffineCongruence`: the odd-weight congruence
  `a₁ + q a₂ ≡ 0 (mod p)` on `ℤ × ℤ`.
* `Papers.arxiv_2606_06403.spinOneNorm`, `Papers.arxiv_2606_06403.signParity`: the spin
  one-norm `(|a₁| + |a₂|) / 2` and negative-entry count `R(a)`.
* `Papers.arxiv_2606_06403.affineShell`, `Papers.arxiv_2606_06403.posParityShell`,
  `Papers.arxiv_2606_06403.negParityShell`: finite shell `ℒ_{k,r}(p, q)` and its
  positive/negative parity parts `ℒ_{k,r}^±(p, q)`.
* `Papers.arxiv_2606_06403.shellCharPos`, `Papers.arxiv_2606_06403.shellCharNeg`,
  `Papers.arxiv_2606_06403.shellCharDiff`,
  `Papers.arxiv_2606_06403.shellRedDiff`: one-variable spin-Fourier congruence characters and
  reduced class in `R̃_spin`.
* `Papers.arxiv_2606_06403.bivarShellCharPos`, `Papers.arxiv_2606_06403.bivarShellCharNeg`,
  `Papers.arxiv_2606_06403.bivarShellCharDiff`, `Papers.arxiv_2606_06403.substYOne`,
  `Papers.arxiv_2606_06403.bivarSymMode`: two-variable `T²` characters, `v = 1` specialization,
  and symmetric bivariate modes `A_{m,n}(u, v)`.
* `Papers.arxiv_2606_06403.IsUsefulLevel`, `Papers.arxiv_2606_06403.IsFirstUsefulLevel`:
  first useful level predicates.

## Main results

* `Papers.arxiv_2606_06403.bivarShellCharDiff_substYOne`: specialization
  `Δ̂_k(p, q; u, 1) = Δ_k(p, q; u)`.
* `Papers.arxiv_2606_06403.two_variable_refinement`,
  `Papers.arxiv_2606_06403.example_L75_L76_two_variable`: two-variable strict refinement over
  the one-variable residue.
* `Papers.arxiv_2606_06403.arithmetic_sensitivity_first_residue`,
  `Papers.arxiv_2606_06403.table_first_useful_all_28`: first-useful separation for `p = 7` and
  all 28 rows of Table 2.
* `Papers.arxiv_2606_06403.orientation_sign_rule`,
  `Papers.arxiv_2606_06403.action_dependence_coord_exchange`: `q ↦ -q` sign rule and `q ↦ q⁻¹`
  action dependence.
-/

public section

namespace Papers.arxiv_2606_06403

open _root_.LaurentPolynomial
open PaperLib
open PaperLib.LaurentPolynomial

private theorem finset_sum_coeff {α : Type*} (s : Finset α) (f : α → LaurentPolynomial ℤ)
    (n : ℤ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx, AddMonoidAlgebra.coeff_add]

private theorem toFinset_sum_eq_list_map_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (f : α → M) :
    (∑ x ∈ l.toFinset, f x) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hl.1),
      List.map_cons, List.sum_cons, ih hl.2]

private theorem odd_int_iff_emod (x : ℤ) : Odd x ↔ x % 2 = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    omega
  · intro h
    refine ⟨x / 2, ?_⟩
    omega

private theorem odd_int_neg (x : ℤ) : Odd (-x) ↔ Odd x := by
  simp only [odd_int_iff_emod]
  omega

private theorem odd_int_ne_zero {x : ℤ} (hx : Odd x) : x ≠ 0 := by
  rw [odd_int_iff_emod] at hx
  omega

private theorem one_le_natAbs_of_odd {x : ℤ} (hx : Odd x) : 1 ≤ x.natAbs := by
  have hx0 : x ≠ 0 := odd_int_ne_zero hx
  exact Int.natAbs_pos.mpr hx0

private theorem natAbs_mod_two_of_odd {x : ℤ} (hx : Odd x) : x.natAbs % 2 = 1 := by
  rw [odd_int_iff_emod] at hx
  omega

/-! ### Affine congruence lattice, norms, parity, and shells (§2.2) -/

/-- Membership in the affine spin congruence lattice
`ℒ(p, q) = {(a₁, a₂) ∈ (2ℤ + 1)² : a₁ + q a₂ ≡ 0 (mod p)}`. -/
def inAffineCongruence (p : ℕ) (q : (ZMod p)ˣ) (a : ℤ × ℤ) : Prop :=
  Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0

theorem inAffineCongruence_def (p : ℕ) (q : (ZMod p)ˣ) :
    inAffineCongruence p q = fun a ↦
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 := (rfl)

theorem inAffineCongruence_iff (p : ℕ) (q : (ZMod p)ˣ) (a : ℤ × ℤ) :
    inAffineCongruence p q a ↔
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 := (Iff.rfl)

/-- The spin one-norm `‖a‖₁ = (|a₁| + |a₂|) / 2` on `ℤ × ℤ`. -/
def spinOneNorm (a : ℤ × ℤ) : ℕ :=
  (a.1.natAbs + a.2.natAbs) / 2

theorem spinOneNorm_def (a : ℤ × ℤ) :
    spinOneNorm a = (a.1.natAbs + a.2.natAbs) / 2 := (rfl)

theorem two_mul_spinOneNorm {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2) :
    2 * spinOneNorm a = a.1.natAbs + a.2.natAbs := by
  have hm1 := natAbs_mod_two_of_odd h1
  have hm2 := natAbs_mod_two_of_odd h2
  rw [spinOneNorm_def]
  omega

theorem spinOneNorm_pos {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2) : 0 < spinOneNorm a := by
  have ha1 := one_le_natAbs_of_odd h1
  have ha2 := one_le_natAbs_of_odd h2
  rw [spinOneNorm_def]
  omega

@[simp]
theorem spinOneNorm_neg (a : ℤ × ℤ) : spinOneNorm (-a.1, -a.2) = spinOneNorm a := by
  simp [spinOneNorm_def]

@[simp]
theorem spinOneNorm_neg_snd (a : ℤ × ℤ) : spinOneNorm (a.1, -a.2) = spinOneNorm a := by
  simp [spinOneNorm_def]

@[simp]
theorem spinOneNorm_swap (a : ℤ × ℤ) : spinOneNorm (a.2, a.1) = spinOneNorm a := by
  simp [spinOneNorm_def, add_comm]

/-- The sign-counting parity function `R(a) = #{j ∈ {1, 2} : a_j < 0}`. -/
def signParity (a : ℤ × ℤ) : ℕ :=
  (if a.1 < 0 then 1 else 0) + (if a.2 < 0 then 1 else 0)

theorem signParity_def (a : ℤ × ℤ) :
    signParity a = (if a.1 < 0 then 1 else 0) + (if a.2 < 0 then 1 else 0) := (rfl)

theorem signParity_le_two (a : ℤ × ℤ) : signParity a ≤ 2 := by
  rw [signParity_def]
  split_ifs <;> omega

theorem signParity_neg {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2) :
    signParity (-a.1, -a.2) = 2 - signParity a := by
  have ha1 := odd_int_ne_zero h1
  have ha2 := odd_int_ne_zero h2
  rw [signParity_def, signParity_def]
  split_ifs <;> omega

theorem signParity_neg_mod_two {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2) :
    signParity (-a.1, -a.2) % 2 = signParity a % 2 := by
  have h := signParity_neg h1 h2
  have hle := signParity_le_two a
  omega

theorem signParity_neg_snd {a : ℤ × ℤ} (h2 : Odd a.2) :
    signParity (a.1, -a.2) % 2 = (signParity a + 1) % 2 := by
  have ha2 := odd_int_ne_zero h2
  rw [signParity_def, signParity_def]
  split_ifs <;> omega

@[simp]
theorem signParity_swap (a : ℤ × ℤ) : signParity (a.2, a.1) = signParity a := by
  simp [signParity_def, add_comm]

/-- Computable square bounding box `[- (2M + 1), 2M + 1]²` in `ℤ × ℤ`. -/
def oddBox (M : ℕ) : Finset (ℤ × ℤ) :=
  let b : ℤ := 2 * (M : ℤ) + 1
  Finset.Icc (-b) b ×ˢ Finset.Icc (-b) b

@[simp]
theorem mem_oddBox (M : ℕ) (a : ℤ × ℤ) :
    a ∈ oddBox M ↔
      -(2 * (M : ℤ) + 1) ≤ a.1 ∧ a.1 ≤ 2 * (M : ℤ) + 1 ∧
        -(2 * (M : ℤ) + 1) ≤ a.2 ∧ a.2 ≤ 2 * (M : ℤ) + 1 := by
  simp [oddBox, Finset.mem_product, Finset.mem_Icc, and_assoc]

theorem mem_oddBox_of_spinOneNorm {k r : ℕ} {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2)
    (hnorm : spinOneNorm a = k + 1 - r) : a ∈ oddBox k := by
  have ha1 := one_le_natAbs_of_odd h1
  have ha2 := one_le_natAbs_of_odd h2
  have htwo := two_mul_spinOneNorm h1 h2
  rw [hnorm] at htwo
  have hb1 : a.1.natAbs ≤ 2 * k + 1 := by omega
  have hb2 : a.2.natAbs ≤ 2 * k + 1 := by omega
  rw [mem_oddBox]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mem_oddBox_succ_of_mem {k : ℕ} {a : ℤ × ℤ} (h : a ∈ oddBox k) :
    a ∈ oddBox (k + 1) := by
  rw [mem_oddBox] at h ⊢
  omega

/-- The affine shell `ℒ_{k,r}(p, q) = {a ∈ ℒ(p, q) : ‖a‖₁ = k - r + 1}`. -/
def affineShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) : Finset (ℤ × ℤ) :=
  (oddBox (k + 1)).filter fun a ↦
    decide (a.1 % 2 = 1 ∧ a.2 % 2 = 1 ∧
      (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ∧ spinOneNorm a = k + 1 - r)

@[simp]
theorem mem_affineShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    a ∈ affineShell p q k r ↔
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ∧
        spinOneNorm a = k + 1 - r := by
  rw [affineShell, Finset.mem_filter, decide_eq_true_eq,
    ← odd_int_iff_emod a.1, ← odd_int_iff_emod a.2]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro ⟨h1, h2, hcong, hnorm⟩
    exact ⟨mem_oddBox_succ_of_mem (mem_oddBox_of_spinOneNorm h1 h2 hnorm),
      h1, h2, hcong, hnorm⟩

theorem le_of_mem_affineShell {p : ℕ} {q : (ZMod p)ˣ} {k r : ℕ} {a : ℤ × ℤ}
    (ha : a ∈ affineShell p q k r) : r ≤ k := by
  rw [mem_affineShell] at ha
  have hpos := spinOneNorm_pos ha.1 ha.2.1
  omega

theorem neg_mem_affineShell_iff (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    (-a.1, -a.2) ∈ affineShell p q k r ↔ a ∈ affineShell p q k r := by
  simp only [mem_affineShell, odd_int_neg, spinOneNorm_neg, Int.cast_neg]
  constructor
  · rintro ⟨h1, h2, hcong, hnorm⟩
    refine ⟨h1, h2, ?_, hnorm⟩
    have hneg : -((a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p)) = 0 := by
      calc -((a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p))
          = -(a.1 : ZMod p) + (q : ZMod p) * -(a.2 : ZMod p) := by ring
        _ = 0 := hcong
    exact neg_eq_zero.mp hneg
  · rintro ⟨h1, h2, hcong, hnorm⟩
    refine ⟨h1, h2, ?_, hnorm⟩
    calc -(a.1 : ZMod p) + (q : ZMod p) * -(a.2 : ZMod p)
        = -((a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p)) := by ring
      _ = 0 := by rw [hcong, neg_zero]

/-- The positive-branch parity shell
`ℒ_{k,r}^+(p, q) = {a ∈ ℒ_{k,r}(p, q) : R(a) ≡ r + 1 (2)}`. -/
def posParityShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) : Finset (ℤ × ℤ) :=
  (affineShell p q k r).filter fun a ↦ decide (signParity a % 2 = (r + 1) % 2)

/-- The negative-branch parity shell
`ℒ_{k,r}^-(p, q) = {a ∈ ℒ_{k,r}(p, q) : R(a) ≡ r (2)}`. -/
def negParityShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) : Finset (ℤ × ℤ) :=
  (affineShell p q k r).filter fun a ↦ decide (signParity a % 2 = r % 2)

@[simp]
theorem mem_posParityShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    a ∈ posParityShell p q k r ↔
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ∧
        spinOneNorm a = k + 1 - r ∧ signParity a % 2 = (r + 1) % 2 := by
  simp only [posParityShell, Finset.mem_filter, mem_affineShell, decide_eq_true_eq, and_assoc]

@[simp]
theorem mem_negParityShell (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    a ∈ negParityShell p q k r ↔
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ∧
        spinOneNorm a = k + 1 - r ∧ signParity a % 2 = r % 2 := by
  simp only [negParityShell, Finset.mem_filter, mem_affineShell, decide_eq_true_eq, and_assoc]

theorem neg_mem_posParityShell_iff (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    (-a.1, -a.2) ∈ posParityShell p q k r ↔ a ∈ posParityShell p q k r := by
  simp only [posParityShell, Finset.mem_filter, decide_eq_true_eq,
    neg_mem_affineShell_iff]
  constructor
  · rintro ⟨ha, hpar⟩
    rw [mem_affineShell] at ha
    rw [signParity_neg_mod_two ha.1 ha.2.1] at hpar
    exact ⟨(mem_affineShell p q k r a).mpr ha, hpar⟩
  · rintro ⟨ha, hpar⟩
    rw [mem_affineShell] at ha
    refine ⟨(mem_affineShell p q k r a).mpr ha, ?_⟩
    rw [signParity_neg_mod_two ha.1 ha.2.1]
    exact hpar

theorem neg_mem_negParityShell_iff (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    (-a.1, -a.2) ∈ negParityShell p q k r ↔ a ∈ negParityShell p q k r := by
  simp only [negParityShell, Finset.mem_filter, decide_eq_true_eq,
    neg_mem_affineShell_iff]
  constructor
  · rintro ⟨ha, hpar⟩
    rw [mem_affineShell] at ha
    rw [signParity_neg_mod_two ha.1 ha.2.1] at hpar
    exact ⟨(mem_affineShell p q k r a).mpr ha, hpar⟩
  · rintro ⟨ha, hpar⟩
    rw [mem_affineShell] at ha
    refine ⟨(mem_affineShell p q k r a).mpr ha, ?_⟩
    rw [signParity_neg_mod_two ha.1 ha.2.1]
    exact hpar

/-! ### One- and two-variable congruence characters (§§2.2–2.3) -/

/-- The positive-branch level-`k` spin-Fourier congruence character `χ_k^+(p, q; u)`. -/
noncomputable def shellCharPos (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : RSpin :=
  ∑ r ∈ Finset.range (k + 1), ∑ a ∈ posParityShell p q k r, LaurentPolynomial.T a.1

/-- The negative-branch level-`k` spin-Fourier congruence character `χ_k^-(p, q; u)`. -/
noncomputable def shellCharNeg (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : RSpin :=
  ∑ r ∈ Finset.range (k + 1), ∑ a ∈ negParityShell p q k r, LaurentPolynomial.T a.1

/-- The level-`k` virtual spin-Fourier difference
`Δ_k(p, q; u) = χ_k^+(p, q; u) - χ_k^-(p, q; u)`. -/
noncomputable def shellCharDiff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : RSpin :=
  shellCharPos p q k - shellCharNeg p q k

theorem shellCharPos_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharPos p q k =
      ∑ r ∈ Finset.range (k + 1), ∑ a ∈ posParityShell p q k r, LaurentPolynomial.T a.1 := (rfl)

theorem shellCharNeg_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharNeg p q k =
      ∑ r ∈ Finset.range (k + 1), ∑ a ∈ negParityShell p q k r, LaurentPolynomial.T a.1 := (rfl)

theorem shellCharDiff_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharDiff p q k = shellCharPos p q k - shellCharNeg p q k := (rfl)

private theorem shell_char_coeff_neg (S : ℕ → Finset (ℤ × ℤ))
    (hS : ∀ r (a : ℤ × ℤ), (-a.1, -a.2) ∈ S r ↔ a ∈ S r) (k : ℕ) (n : ℤ) :
    (∑ r ∈ Finset.range (k + 1), ∑ a ∈ S r, (LaurentPolynomial.T a.1 : RSpin)).coeff (-n) =
      (∑ r ∈ Finset.range (k + 1), ∑ a ∈ S r, (LaurentPolynomial.T a.1 : RSpin)).coeff n := by
  simp only [finset_sum_coeff, LaurentPolynomial.T_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_bij (fun a _ ↦ (-a.1, -a.2)) ?_ ?_ ?_ ?_
  · intro a ha; exact (hS r a).mpr ha
  · intro a₁ _ a₂ _ h
    ext <;> have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega
  · intro b hb; refine ⟨(-b.1, -b.2), ?_, by simp⟩; simpa using (hS r b).mpr hb
  · intro a _
    simp only
    split_ifs with h₁ h₂ h₃ <;> first | rfl | omega

theorem shellCharPos_mem_invariant (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharPos p q k ∈ RSpinInvariant := by
  rw [mem_RSpinInvariant_iff, shellCharPos_def]
  exact shell_char_coeff_neg (posParityShell p q k) (neg_mem_posParityShell_iff p q k) k

theorem shellCharNeg_mem_invariant (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharNeg p q k ∈ RSpinInvariant := by
  rw [mem_RSpinInvariant_iff, shellCharNeg_def]
  exact shell_char_coeff_neg (negParityShell p q k) (neg_mem_negParityShell_iff p q k) k

theorem shellCharDiff_mem_invariant (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharDiff p q k ∈ RSpinInvariant := by
  rw [shellCharDiff_def]
  exact RSpinInvariant.sub_mem
    (shellCharPos_mem_invariant p q k) (shellCharNeg_mem_invariant p q k)

/-- The reduced level-`k` spin-Fourier residue `Δ̃_k(p, q; u) ∈ R̃_spin`. -/
noncomputable def shellRedDiff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : RSpinReduced :=
  toRSpinReduced ⟨shellCharDiff p q k, shellCharDiff_mem_invariant p q k⟩

theorem shellRedDiff_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellRedDiff p q k =
      toRSpinReduced ⟨shellCharDiff p q k, shellCharDiff_mem_invariant p q k⟩ := (rfl)

/-- The two-variable positive spin-Fourier character `χ̂_k^+(p, q; u, v)`. -/
noncomputable def bivarShellCharPos (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    BivariateLaurent ℤ :=
  ∑ r ∈ Finset.range (k + 1), ∑ a ∈ posParityShell p q k r, LaurentPolynomial.monomial ℤ a.1 a.2

/-- The two-variable negative spin-Fourier character `χ̂_k^-(p, q; u, v)`. -/
noncomputable def bivarShellCharNeg (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    BivariateLaurent ℤ :=
  ∑ r ∈ Finset.range (k + 1), ∑ a ∈ negParityShell p q k r, LaurentPolynomial.monomial ℤ a.1 a.2

/-- The two-variable spin-Fourier residue `Δ̂_k(p, q; u, v)`. -/
noncomputable def bivarShellCharDiff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    BivariateLaurent ℤ :=
  bivarShellCharPos p q k - bivarShellCharNeg p q k

/-- Alias matching `Δ̂_k(p, q; u, v)`. -/
noncomputable abbrev bivarShellDiff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    BivariateLaurent ℤ :=
  bivarShellCharDiff p q k

theorem bivarShellCharPos_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    bivarShellCharPos p q k =
      ∑ r ∈ Finset.range (k + 1),
        ∑ a ∈ posParityShell p q k r, LaurentPolynomial.monomial ℤ a.1 a.2 := (rfl)

theorem bivarShellCharNeg_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    bivarShellCharNeg p q k =
      ∑ r ∈ Finset.range (k + 1),
        ∑ a ∈ negParityShell p q k r, LaurentPolynomial.monomial ℤ a.1 a.2 := (rfl)

theorem bivarShellCharDiff_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    bivarShellCharDiff p q k = bivarShellCharPos p q k - bivarShellCharNeg p q k := (rfl)

/-- Specialization homomorphism `ℤ[u±¹, v±¹] →+* ℤ[u±¹]` sending `(u, v) ↦ (u, 1)`. -/
noncomputable def substYOne : BivariateLaurent ℤ →+* RSpin :=
  LaurentPolynomial.evalTwo LaurentPolynomial.C (LaurentPolynomial.genericUnit ℤ) 1

theorem substYOne_def :
    substYOne =
      LaurentPolynomial.evalTwo LaurentPolynomial.C (LaurentPolynomial.genericUnit ℤ) 1 := (rfl)

theorem substYOne_C_C (c : ℤ) :
    substYOne (LaurentPolynomial.C (LaurentPolynomial.C c)) = LaurentPolynomial.C c := by
  simp [substYOne_def]

@[simp]
theorem substYOne_varX : substYOne (LaurentPolynomial.varX ℤ) = LaurentPolynomial.T 1 := by
  simp [substYOne_def]

@[simp]
theorem substYOne_varY : substYOne (LaurentPolynomial.varY ℤ) = 1 := by
  simp [substYOne_def]

@[simp]
theorem substYOne_monomial (l m : ℤ) :
    substYOne (LaurentPolynomial.monomial ℤ l m) = LaurentPolynomial.T l := by
  simp [substYOne_def, LaurentPolynomial.genericUnit_zpow_val]

theorem bivarShellCharPos_substYOne (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    substYOne (bivarShellCharPos p q k) = shellCharPos p q k := by
  simp [bivarShellCharPos_def, shellCharPos_def, map_sum]

theorem bivarShellCharNeg_substYOne (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    substYOne (bivarShellCharNeg p q k) = shellCharNeg p q k := by
  simp [bivarShellCharNeg_def, shellCharNeg_def, map_sum]

/-- **Proposition (The one-variable residue is a specialization, `§2.3`).**
For every `p`, `q`, and level `k`, `Δ̂_k(p, q; u, 1) = Δ_k(p, q; u)`. -/
theorem bivarShellCharDiff_substYOne (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    substYOne (bivarShellCharDiff p q k) = shellCharDiff p q k := by
  rw [bivarShellCharDiff_def, map_sub, bivarShellCharPos_substYOne, bivarShellCharNeg_substYOne,
    shellCharDiff_def]

theorem bivarShellDiff_substYOne (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    substYOne (bivarShellDiff p q k) = shellCharDiff p q k :=
  bivarShellCharDiff_substYOne p q k

/-- Symmetric two-variable mode `A_{m,n}(u, v) = u^m v^n + u^{-m} v^{-n}`. -/
noncomputable def bivarSymMode (m n : ℤ) : BivariateLaurent ℤ :=
  LaurentPolynomial.monomial ℤ m n + LaurentPolynomial.monomial ℤ (-m) (-n)

theorem bivarSymMode_def (m n : ℤ) :
    bivarSymMode m n =
      LaurentPolynomial.monomial ℤ m n + LaurentPolynomial.monomial ℤ (-m) (-n) := (rfl)

theorem bivarSymMode_substYOne (m : ℕ+) (n : ℤ) :
    substYOne (bivarSymMode (m : ℤ) n) = symMode m := by
  simp [bivarSymMode_def, symMode_def]

theorem bivarSymMode_substYOne_int (m n : ℤ) :
    substYOne (bivarSymMode m n) = LaurentPolynomial.T m + LaurentPolynomial.T (-m) := by
  simp [bivarSymMode_def]

/-- **Proposition (Two-variable refinement, `§2.3`).**
The two-variable residue `Δ̂_k` is at least as fine as `Δ_k`: differing one-variable characters
force differing two-variable residues, and equality at `v = 1` equates both `Δ_k` and `Δ̃_k`. -/
theorem two_variable_refinement (p : ℕ) (q q' : (ZMod p)ˣ) (k : ℕ) :
    (shellCharDiff p q k ≠ shellCharDiff p q' k →
      bivarShellCharDiff p q k ≠ bivarShellCharDiff p q' k) ∧
      (substYOne (bivarShellCharDiff p q k) = substYOne (bivarShellCharDiff p q' k) →
        shellCharDiff p q k = shellCharDiff p q' k ∧
          shellRedDiff p q k = shellRedDiff p q' k) := by
  refine ⟨?_, ?_⟩
  · intro hne hb
    apply hne
    rw [← bivarShellCharDiff_substYOne p q k, ← bivarShellCharDiff_substYOne p q' k, hb]
  · intro heq
    rw [bivarShellCharDiff_substYOne, bivarShellCharDiff_substYOne] at heq
    refine ⟨heq, ?_⟩
    simp only [shellRedDiff_def]
    congr 2

/-! ### First useful level and fast computable evaluator (§2.4 & Appendix A) -/

/-- A level `k` is useful for `(p, q)` if `dim χ_k^+ = dim χ_k^- ≠ 0` and `χ_k^+ ≠ χ_k^-`. -/
def IsUsefulLevel (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Prop :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) ≠ 0 ∧
    shellCharPos p q k ≠ shellCharNeg p q k

/-- The first useful level for `(p, q)` is the smallest useful `k`. -/
def IsFirstUsefulLevel (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Prop :=
  IsUsefulLevel p q k ∧ ∀ j < k, ¬ IsUsefulLevel p q j

theorem isUsefulLevel_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    IsUsefulLevel p q k ↔
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) =
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) ∧
        LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) ≠ 0 ∧
        shellCharPos p q k ≠ shellCharNeg p q k := Iff.rfl

theorem isFirstUsefulLevel_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    IsFirstUsefulLevel p q k ↔ IsUsefulLevel p q k ∧ ∀ j < k, ¬ IsUsefulLevel p q j := Iff.rfl

theorem eval_one_shellCharPos (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) =
      ((∑ r ∈ Finset.range (k + 1), (posParityShell p q k r).card : ℕ) : ℤ) := by
  simp [shellCharPos_def, map_sum]

theorem eval_one_shellCharNeg (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) =
      ((∑ r ∈ Finset.range (k + 1), (negParityShell p q k r).card : ℕ) : ℤ) := by
  simp [shellCharNeg_def, map_sum]

theorem isUsefulLevel_iff_card (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    IsUsefulLevel p q k ↔
      (∑ r ∈ Finset.range (k + 1), (posParityShell p q k r).card) =
          (∑ r ∈ Finset.range (k + 1), (negParityShell p q k r).card) ∧
        (∑ r ∈ Finset.range (k + 1), (posParityShell p q k r).card) ≠ 0 ∧
        shellCharPos p q k ≠ shellCharNeg p q k := by
  rw [isUsefulLevel_def, eval_one_shellCharPos, eval_one_shellCharNeg]
  norm_cast

/-- Computable odd integers in `[-(2M + 1), 2M + 1]`. -/
def oddList (M : ℕ) : List ℤ :=
  (List.range (2 * M + 2)).map fun (i : ℕ) ↦ 2 * (i : ℤ) - (2 * (M : ℤ) + 1)

theorem oddList_nodup (M : ℕ) : (oddList M).Nodup := by
  rw [oddList]
  refine List.nodup_range.map ?_
  intro a b hab
  dsimp only at hab
  omega

theorem mem_oddList (M : ℕ) (x : ℤ) :
    x ∈ oddList M ↔ Odd x ∧ -(2 * (M : ℤ) + 1) ≤ x ∧ x ≤ 2 * (M : ℤ) + 1 := by
  rw [oddList, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨⟨(i : ℤ) - (M : ℤ) - 1, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨t, rfl⟩, hlo, hhi⟩
    refine ⟨(t + (M : ℤ) + 1).toNat, ?_, by omega⟩
    rw [List.mem_range]
    omega

/-- Computable pairs `(a₁, a₂)` with `a₁ + qZ a₂ ≡ 0 (mod p)` and `‖a‖₁ ≤ k + 1`. -/
def shellPairsList (p : ℕ) (qZ : ℤ) (k : ℕ) : List (ℤ × ℤ) :=
  (oddList k).flatMap fun a₁ ↦
    (oddList k).filterMap fun a₂ ↦
      if (a₁ + qZ * a₂) % (p : ℤ) == 0 && spinOneNorm (a₁, a₂) ≤ k + 1 then
        some (a₁, a₂)
      else
        none

theorem shellPairsList_nodup (p : ℕ) (qZ : ℤ) (k : ℕ) : (shellPairsList p qZ k).Nodup := by
  rw [shellPairsList, List.nodup_flatMap]
  refine ⟨fun a₁ _ ↦ ?_, ?_⟩
  · refine (oddList_nodup k).filterMap ?_
    intro a₂ a₂' b h₁ h₂
    by_cases c₁ : ((a₁ + qZ * a₂) % (p : ℤ) == 0 && spinOneNorm (a₁, a₂) ≤ k + 1) = true
    · simp only [c₁, ↓reduceIte] at h₁
      by_cases c₂ : ((a₁ + qZ * a₂') % (p : ℤ) == 0 && spinOneNorm (a₁, a₂') ≤ k + 1) = true
      · simp only [c₂, ↓reduceIte] at h₂
        have heq : (a₁, a₂) = (a₁, a₂') := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
        exact (Prod.ext_iff.mp heq).2
      · simp only [Bool.not_eq_true] at c₂
        simp [c₂] at h₂
    · simp only [Bool.not_eq_true] at c₁
      simp [c₁] at h₁
  · refine List.Pairwise.imp (fun {a₁ a₁'} hne x hx₁ hx₂ ↦ ?_) (oddList_nodup k)
    simp only [List.mem_filterMap] at hx₁ hx₂
    obtain ⟨a₂, _, h₁⟩ := hx₁
    obtain ⟨a₂', _, h₂⟩ := hx₂
    by_cases c₁ : ((a₁ + qZ * a₂) % (p : ℤ) == 0 && spinOneNorm (a₁, a₂) ≤ k + 1) = true
    · simp only [c₁, ↓reduceIte, Option.some.injEq] at h₁
      by_cases c₂ :
          ((a₁' + qZ * a₂') % (p : ℤ) == 0 && spinOneNorm (a₁', a₂') ≤ k + 1) = true
      · simp only [c₂, ↓reduceIte, Option.some.injEq] at h₂
        have heq : (a₁, a₂) = (a₁', a₂') := h₁.trans h₂.symm
        exact hne (Prod.ext_iff.mp heq).1
      · simp only [Bool.not_eq_true] at c₂
        simp [c₂] at h₂
    · simp only [Bool.not_eq_true] at c₁
      simp [c₁] at h₁

theorem mem_shellPairsList (p : ℕ) (qZ : ℤ) (k : ℕ) (a : ℤ × ℤ) :
    a ∈ shellPairsList p qZ k ↔
      a.1 ∈ oddList k ∧ a.2 ∈ oddList k ∧
        (a.1 + qZ * a.2) % (p : ℤ) = 0 ∧ spinOneNorm a ≤ k + 1 := by
  simp only [shellPairsList, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, h⟩
    split_ifs at h with hc
    · cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨ha₁, ha₂, hc.1, hc.2⟩
  · rintro ⟨ha₁, ha₂, hmod, hnorm⟩
    refine ⟨a.1, ha₁, a.2, ha₂, ?_⟩
    simp [hmod, hnorm]

/-- Computable list of positive-parity lattice points at level `k`. -/
def shellPosList (p : ℕ) (qZ : ℤ) (k : ℕ) : List (ℤ × ℤ) :=
  (shellPairsList p qZ k).filter fun a ↦
    (k + 1 - spinOneNorm a + signParity a) % 2 == 1

/-- Computable list of negative-parity lattice points at level `k`. -/
def shellNegList (p : ℕ) (qZ : ℤ) (k : ℕ) : List (ℤ × ℤ) :=
  (shellPairsList p qZ k).filter fun a ↦
    (k + 1 - spinOneNorm a + signParity a) % 2 == 0

theorem shellPosList_nodup (p : ℕ) (qZ : ℤ) (k : ℕ) : (shellPosList p qZ k).Nodup :=
  (shellPairsList_nodup p qZ k).filter _

theorem shellNegList_nodup (p : ℕ) (qZ : ℤ) (k : ℕ) : (shellNegList p qZ k).Nodup :=
  (shellPairsList_nodup p qZ k).filter _

private theorem cong_iff_emod {p : ℕ} {q : (ZMod p)ˣ} {qZ : ℤ}
    (hq : (q : ZMod p) = (qZ : ZMod p)) (a : ℤ × ℤ) :
    (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ↔
      (a.1 + qZ * a.2) % (p : ℤ) = 0 := by
  have hcast : ((a.1 + qZ * a.2 : ℤ) : ZMod p) =
      (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) := by
    push_cast
    rw [hq]
  rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

theorem mem_shellPosList_iff (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) (a : ℤ × ℤ) :
    a ∈ shellPosList p qZ k ↔
      ∃ r ∈ Finset.range (k + 1), a ∈ posParityShell p q k r := by
  rw [shellPosList, List.mem_filter, mem_shellPairsList, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha₁, ha₂, hmod, hnorm⟩, hpar⟩
    rw [mem_oddList] at ha₁ ha₂
    have hpos := spinOneNorm_pos ha₁.1 ha₂.1
    refine ⟨k + 1 - spinOneNorm a, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mem_posParityShell]
    exact ⟨ha₁.1, ha₂.1, (cong_iff_emod hq a).mpr hmod, by omega, by omega⟩
  · rintro ⟨r, hr, ha⟩
    rw [Finset.mem_range] at hr
    rw [mem_posParityShell] at ha
    obtain ⟨h1, h2, hcong, hnorm, hpar⟩ := ha
    have hpos := spinOneNorm_pos h1 h2
    have hbox := mem_oddBox_of_spinOneNorm h1 h2 hnorm
    rw [mem_oddBox] at hbox
    refine ⟨⟨?_, ?_, (cong_iff_emod hq a).mp hcong, by omega⟩, by omega⟩
    · exact (mem_oddList k a.1).mpr ⟨h1, hbox.1, hbox.2.1⟩
    · exact (mem_oddList k a.2).mpr ⟨h2, hbox.2.2.1, hbox.2.2.2⟩

theorem mem_shellNegList_iff (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) (a : ℤ × ℤ) :
    a ∈ shellNegList p qZ k ↔
      ∃ r ∈ Finset.range (k + 1), a ∈ negParityShell p q k r := by
  rw [shellNegList, List.mem_filter, mem_shellPairsList, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha₁, ha₂, hmod, hnorm⟩, hpar⟩
    rw [mem_oddList] at ha₁ ha₂
    have hpos := spinOneNorm_pos ha₁.1 ha₂.1
    refine ⟨k + 1 - spinOneNorm a, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mem_negParityShell]
    exact ⟨ha₁.1, ha₂.1, (cong_iff_emod hq a).mpr hmod, by omega, by omega⟩
  · rintro ⟨r, hr, ha⟩
    rw [Finset.mem_range] at hr
    rw [mem_negParityShell] at ha
    obtain ⟨h1, h2, hcong, hnorm, hpar⟩ := ha
    have hpos := spinOneNorm_pos h1 h2
    have hbox := mem_oddBox_of_spinOneNorm h1 h2 hnorm
    rw [mem_oddBox] at hbox
    refine ⟨⟨?_, ?_, (cong_iff_emod hq a).mp hcong, by omega⟩, by omega⟩
    · exact (mem_oddList k a.1).mpr ⟨h1, hbox.1, hbox.2.1⟩
    · exact (mem_oddList k a.2).mpr ⟨h2, hbox.2.2.1, hbox.2.2.2⟩

private theorem posParityShell_disjoint (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (posParityShell p q k) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_posParityShell] at ha₁ ha₂
  omega

private theorem negParityShell_disjoint (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (negParityShell p q k) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_negParityShell] at ha₁ ha₂
  omega

theorem sum_posParityShell_eq_list {M : Type*} [AddCommMonoid M]
    (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ) (hq : (q : ZMod p) = (qZ : ZMod p))
    (k : ℕ) (f : ℤ × ℤ → M) :
    (∑ r ∈ Finset.range (k + 1), ∑ a ∈ posParityShell p q k r, f a) =
      ((shellPosList p qZ k).map f).sum := by
  rw [← Finset.sum_biUnion (posParityShell_disjoint p q k)]
  have heq : (Finset.range (k + 1)).biUnion (posParityShell p q k) =
      (shellPosList p qZ k).toFinset := by
    ext a
    simp [Finset.mem_biUnion, List.mem_toFinset, mem_shellPosList_iff p q qZ hq k a]
  rw [heq, toFinset_sum_eq_list_map_sum _ (shellPosList_nodup p qZ k)]

theorem sum_negParityShell_eq_list {M : Type*} [AddCommMonoid M]
    (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ) (hq : (q : ZMod p) = (qZ : ZMod p))
    (k : ℕ) (f : ℤ × ℤ → M) :
    (∑ r ∈ Finset.range (k + 1), ∑ a ∈ negParityShell p q k r, f a) =
      ((shellNegList p qZ k).map f).sum := by
  rw [← Finset.sum_biUnion (negParityShell_disjoint p q k)]
  have heq : (Finset.range (k + 1)).biUnion (negParityShell p q k) =
      (shellNegList p qZ k).toFinset := by
    ext a
    simp [Finset.mem_biUnion, List.mem_toFinset, mem_shellNegList_iff p q qZ hq k a]
  rw [heq, toFinset_sum_eq_list_map_sum _ (shellNegList_nodup p qZ k)]

theorem shellCharPos_eq_listSum (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    shellCharPos p q k = ((shellPosList p qZ k).map fun a ↦ LaurentPolynomial.T a.1).sum :=
  sum_posParityShell_eq_list p q qZ hq k (fun a ↦ LaurentPolynomial.T a.1)

theorem shellCharNeg_eq_listSum (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    shellCharNeg p q k = ((shellNegList p qZ k).map fun a ↦ LaurentPolynomial.T a.1).sum :=
  sum_negParityShell_eq_list p q qZ hq k (fun a ↦ LaurentPolynomial.T a.1)

theorem bivarShellCharPos_eq_listSum (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    bivarShellCharPos p q k =
      ((shellPosList p qZ k).map fun a ↦ LaurentPolynomial.monomial ℤ a.1 a.2).sum :=
  sum_posParityShell_eq_list p q qZ hq k (fun a ↦ LaurentPolynomial.monomial ℤ a.1 a.2)

theorem bivarShellCharNeg_eq_listSum (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    bivarShellCharNeg p q k =
      ((shellNegList p qZ k).map fun a ↦ LaurentPolynomial.monomial ℤ a.1 a.2).sum :=
  sum_negParityShell_eq_list p q qZ hq k (fun a ↦ LaurentPolynomial.monomial ℤ a.1 a.2)

private theorem list_sum_T_coeff (l : List (ℤ × ℤ)) (m : ℤ) :
    ((l.map fun a ↦ (LaurentPolynomial.T a.1 : RSpin)).sum).coeff m =
      ((l.countP fun a ↦ a.1 == m : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, List.countP_cons, ih]
    by_cases hm : a.1 = m
    · simp [hm, add_comm]
    · simp [hm]

private theorem list_sum_T_eval_one (l : List (ℤ × ℤ)) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      ((l.map fun a ↦ (LaurentPolynomial.T a.1 : RSpin)).sum) = (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih, add_comm]

theorem eval_one_shellCharPos_eq_length (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) =
      ((shellPosList p qZ k).length : ℤ) := by
  rw [shellCharPos_eq_listSum p q qZ hq k, list_sum_T_eval_one]

theorem eval_one_shellCharNeg_eq_length (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) =
      ((shellNegList p qZ k).length : ℤ) := by
  rw [shellCharNeg_eq_listSum p q qZ hq k, list_sum_T_eval_one]

theorem coeff_shellCharPos_eq_countP (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) (m : ℤ) :
    (shellCharPos p q k).coeff m =
      (((shellPosList p qZ k).countP fun a ↦ a.1 == m : ℕ) : ℤ) := by
  rw [shellCharPos_eq_listSum p q qZ hq k, list_sum_T_coeff]

theorem coeff_shellCharNeg_eq_countP (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) (m : ℤ) :
    (shellCharNeg p q k).coeff m =
      (((shellNegList p qZ k).countP fun a ↦ a.1 == m : ℕ) : ℤ) := by
  rw [shellCharNeg_eq_listSum p q qZ hq k, list_sum_T_coeff]

/-- Computable Boolean check for `IsUsefulLevel`. -/
def isUsefulBool (p : ℕ) (qZ : ℤ) (j : ℕ) : Bool :=
  let pos := shellPosList p qZ j
  let neg := shellNegList p qZ j
  (pos.length == neg.length) && (0 < pos.length) &&
    ((oddList j).any fun x ↦
      pos.countP (fun a ↦ a.1 == x) != neg.countP (fun a ↦ a.1 == x))

/-- Computable Boolean check for `IsFirstUsefulLevel`. -/
def isFirstUsefulBool (p : ℕ) (qZ : ℤ) (k : ℕ) : Bool :=
  isUsefulBool p qZ k && (List.range k).all fun j ↦ !isUsefulBool p qZ j

/-- Computable Boolean check that exponents match `[-(m : ℤ), m]` or `[m, -(m : ℤ)]`. -/
def isSymModeList (xs : List ℤ) (m : ℕ) : Bool :=
  match xs with
  | [a, b] => (a == -(m : ℤ) && b == (m : ℤ)) || (a == (m : ℤ) && b == -(m : ℤ))
  | _ => false

/-- Computable check for one Table 2 row `(p, qZ, k, mPos, mNeg)`. -/
def checkFirstUsefulRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, qZ, k, mPos, mNeg) := row
  isFirstUsefulBool p (qZ : ℤ) k &&
    isSymModeList ((shellPosList p (qZ : ℤ) k).map Prod.fst) mPos &&
    isSymModeList ((shellNegList p (qZ : ℤ) k).map Prod.fst) mNeg

theorem isUsefulBool_iff (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (j : ℕ) :
    isUsefulBool p qZ j = true ↔ IsUsefulLevel p q j := by
  rw [isUsefulBool, isUsefulLevel_def,
    eval_one_shellCharPos_eq_length p q qZ hq j, eval_one_shellCharNeg_eq_length p q qZ hq j]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, bne_iff_ne,
    and_assoc]
  have h1 : ((shellPosList p qZ j).length : ℤ) = ((shellNegList p qZ j).length : ℤ) ↔
      (shellPosList p qZ j).length = (shellNegList p qZ j).length := Int.ofNat_inj
  have h2 : ((shellPosList p qZ j).length : ℤ) ≠ 0 ↔ 0 < (shellPosList p qZ j).length := by omega
  rw [h1, h2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨x, _, hne⟩
    intro hchar
    have hcoeff := congrArg (fun f : RSpin ↦ f.coeff x) hchar
    rw [coeff_shellCharPos_eq_countP p q qZ hq j x,
      coeff_shellCharNeg_eq_countP p q qZ hq j x] at hcoeff
    exact hne (Int.ofNat.inj hcoeff)
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    ext x
    rw [coeff_shellCharPos_eq_countP p q qZ hq j x, coeff_shellCharNeg_eq_countP p q qZ hq j x]
    by_cases hx : x ∈ oddList j
    · exact congrArg Int.ofNat (hnone x hx)
    · have hcpos : (shellPosList p qZ j).countP (fun a ↦ a.1 == x) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp only [beq_iff_eq]
        intro ha1
        rw [shellPosList, List.mem_filter, mem_shellPairsList] at ha
        exact hx (ha1 ▸ ha.1.1)
      have hcneg : (shellNegList p qZ j).countP (fun a ↦ a.1 == x) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp only [beq_iff_eq]
        intro ha1
        rw [shellNegList, List.mem_filter, mem_shellPairsList] at ha
        exact hx (ha1 ▸ ha.1.1)
      rw [hcpos, hcneg]

theorem isFirstUsefulBool_sound (p : ℕ) (q : (ZMod p)ˣ) (qZ : ℤ)
    (hq : (q : ZMod p) = (qZ : ZMod p)) (k : ℕ) (hb : isFirstUsefulBool p qZ k = true) :
    IsFirstUsefulLevel p q k := by
  simp only [isFirstUsefulBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at hb
  refine ⟨(isUsefulBool_iff p q qZ hq k).mp hb.1, fun j hj ↦ ?_⟩
  rw [← isUsefulBool_iff p q qZ hq j, hb.2 j hj]
  decide

private theorem symMode_of_isSymModeList (l : List (ℤ × ℤ)) (m : ℕ+)
    (hm : isSymModeList (l.map Prod.fst) m = true) :
    (l.map fun a ↦ (LaurentPolynomial.T a.1 : RSpin)).sum = symMode m := by
  have hcomp : (l.map fun a ↦ (LaurentPolynomial.T a.1 : RSpin)).sum =
      ((l.map Prod.fst).map (LaurentPolynomial.T : ℤ → RSpin)).sum := by
    rw [List.map_map]; rfl
  rw [hcomp]
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [isSymModeList] at hm
  · simp [isSymModeList] at hm
  · simp only [List.map_cons, List.map_nil, isSymModeList, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb, symMode_def, add_comm]
    · simp [ha, hb, symMode_def]
  · simp [isSymModeList] at hm

theorem checkFirstUsefulRow_sound (p qZ k mPos mNeg : ℕ)
    (hq : Nat.Coprime qZ p) (hmPos : 0 < mPos) (hmNeg : 0 < mNeg)
    (hcheck : checkFirstUsefulRow (p, qZ, k, mPos, mNeg) = true) :
    IsFirstUsefulLevel p (ZMod.unitOfCoprime qZ hq) k ∧
      shellCharPos p (ZMod.unitOfCoprime qZ hq) k = symMode ⟨mPos, hmPos⟩ ∧
      shellCharNeg p (ZMod.unitOfCoprime qZ hq) k = symMode ⟨mNeg, hmNeg⟩ := by
  simp only [checkFirstUsefulRow, Bool.and_eq_true] at hcheck
  have hcast : ((ZMod.unitOfCoprime qZ hq : (ZMod p)ˣ) : ZMod p) = ((qZ : ℤ) : ZMod p) := by
    simp [ZMod.coe_unitOfCoprime]
  refine ⟨isFirstUsefulBool_sound p _ qZ hcast k hcheck.1.1, ?_, ?_⟩
  · rw [shellCharPos_eq_listSum p _ qZ hcast k]
    exact symMode_of_isSymModeList _ ⟨mPos, hmPos⟩ hcheck.1.2
  · rw [shellCharNeg_eq_listSum p _ qZ hcast k]
    exact symMode_of_isSymModeList _ ⟨mNeg, hmNeg⟩ hcheck.2

/-! ### Concrete examples, arithmetic sensitivity, and Appendix A Table 2 -/

/-- **Example (`§2.3`, The first `L(5, 2)` two-variable residue).**
At level `k = 1`, `Δ̂₁(5, 2; u, v) = u v⁻³ + u⁻¹ v³ - u³ v - u⁻³ v⁻¹`,
and `Δ̂₁(5, 2; u, 1) = A₁(u) - A₃(u)`. -/
theorem example_L52_two_variable :
    let q₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    bivarShellCharDiff 5 q₂ 1 =
        LaurentPolynomial.monomial ℤ 1 (-3) + LaurentPolynomial.monomial ℤ (-1) 3 -
          LaurentPolynomial.monomial ℤ 3 1 - LaurentPolynomial.monomial ℤ (-3) (-1) ∧
      substYOne (bivarShellCharDiff 5 q₂ 1) = symMode 1 - symMode 3 := by
  intro q₂
  have hcast : (q₂ : ZMod 5) = ((2 : ℤ) : ZMod 5) := by simp [q₂, ZMod.coe_unitOfCoprime]
  have hposL : shellPosList 5 2 1 = [(-1, 3), (1, -3)] := by decide
  have hnegL : shellNegList 5 2 1 = [(-3, -1), (3, 1)] := by decide
  have hbiv : bivarShellCharDiff 5 q₂ 1 =
      LaurentPolynomial.monomial ℤ 1 (-3) + LaurentPolynomial.monomial ℤ (-1) 3 -
        LaurentPolynomial.monomial ℤ 3 1 - LaurentPolynomial.monomial ℤ (-3) (-1) := by
    rw [bivarShellCharDiff_def, bivarShellCharPos_eq_listSum 5 q₂ 2 hcast 1,
      bivarShellCharNeg_eq_listSum 5 q₂ 2 hcast 1, hposL, hnegL]
    simp [add_comm, sub_sub]
  refine ⟨hbiv, ?_⟩
  rw [hbiv]
  simp only [map_sub, map_add, substYOne_monomial, symMode_def]
  abel

/-- **Example (`§2.3`, A two-variable separation invisible after one specialization).**
For `L(7, 5)` and `L(7, 6)` at level `k = 1`, `Δ̂₁(7, 5; u, v) = u v⁻³ + u⁻¹ v³` while
`Δ̂₁(7, 6; u, v) = u v + u⁻¹ v⁻¹`, so `Δ̂₁(7, 5) ≠ Δ̂₁(7, 6)` yet both specialize at `v = 1`
to `u + u⁻¹`. -/
theorem example_L75_L76_two_variable :
    let q₅ : (ZMod 7)ˣ := ZMod.unitOfCoprime 5 (by decide)
    let q₆ : (ZMod 7)ˣ := ZMod.unitOfCoprime 6 (by decide)
    bivarShellCharDiff 7 q₅ 1 =
        LaurentPolynomial.monomial ℤ 1 (-3) + LaurentPolynomial.monomial ℤ (-1) 3 ∧
      bivarShellCharDiff 7 q₆ 1 =
        LaurentPolynomial.monomial ℤ 1 1 + LaurentPolynomial.monomial ℤ (-1) (-1) ∧
      bivarShellCharDiff 7 q₅ 1 ≠ bivarShellCharDiff 7 q₆ 1 ∧
      substYOne (bivarShellCharDiff 7 q₅ 1) =
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∧
      substYOne (bivarShellCharDiff 7 q₆ 1) =
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  intro q₅ q₆
  have hcast5 : (q₅ : ZMod 7) = ((5 : ℤ) : ZMod 7) := by simp [q₅, ZMod.coe_unitOfCoprime]
  have hcast6 : (q₆ : ZMod 7) = ((6 : ℤ) : ZMod 7) := by simp [q₆, ZMod.coe_unitOfCoprime]
  have h5p : shellPosList 7 5 1 = [(-1, 3), (1, -3)] := by decide
  have h5n : shellNegList 7 5 1 = [] := by decide
  have h6p : shellPosList 7 6 1 = [(-1, -1), (1, 1)] := by decide
  have h6n : shellNegList 7 6 1 = [] := by decide
  have h5 : bivarShellCharDiff 7 q₅ 1 =
      LaurentPolynomial.monomial ℤ 1 (-3) + LaurentPolynomial.monomial ℤ (-1) 3 := by
    rw [bivarShellCharDiff_def, bivarShellCharPos_eq_listSum 7 q₅ 5 hcast5 1,
      bivarShellCharNeg_eq_listSum 7 q₅ 5 hcast5 1, h5p, h5n]
    simp [add_comm]
  have h6 : bivarShellCharDiff 7 q₆ 1 =
      LaurentPolynomial.monomial ℤ 1 1 + LaurentPolynomial.monomial ℤ (-1) (-1) := by
    rw [bivarShellCharDiff_def, bivarShellCharPos_eq_listSum 7 q₆ 6 hcast6 1,
      bivarShellCharNeg_eq_listSum 7 q₆ 6 hcast6 1, h6p, h6n]
    simp [add_comm]
  have hne : bivarShellCharDiff 7 q₅ 1 ≠ bivarShellCharDiff 7 q₆ 1 := by
    intro heq
    have hc := congrArg (fun f : BivariateLaurent ℤ ↦ (f.coeff (-3)).coeff 1) heq
    rw [h5, h6] at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.coeff_coeff_monomial] at hc
    norm_num at hc
  refine ⟨h5, h6, hne, ?_, ?_⟩
  · rw [h5]; simp
  · rw [h6]; simp

private theorem shellRedDiff_eq_sub_symModeRed (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    {m n : ℕ+} (hm : shellCharPos p q k = symMode m) (hn : shellCharNeg p q k = symMode n) :
    shellRedDiff p q k = symModeRed m - symModeRed n := by
  rw [shellRedDiff_def]
  have hd : (⟨shellCharDiff p q k, shellCharDiff_mem_invariant p q k⟩ : RSpinInvariant) =
      symModeInv m - symModeInv n := by
    apply Subtype.ext
    change shellCharDiff p q k = ((symModeInv m - symModeInv n : RSpinInvariant) : RSpin)
    rw [shellCharDiff_def, hm, hn, AddSubgroupClass.coe_sub, symModeInv_coe, symModeInv_coe]
  rw [hd, map_sub, symModeRed_def, symModeRed_def]

/-- **Example (`§2.3`, Fixed `p`, different `q`).**
At `p = 7, k = 2`, `shellRedDiff 7 2 2 ≠ shellRedDiff 7 3 2`. -/
theorem example_p7_q2_q3 :
    let q₂ : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let q₃ : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
    shellRedDiff 7 q₂ 2 = symModeRed 1 - symModeRed 5 ∧
      shellRedDiff 7 q₃ 2 = symModeRed 1 - symModeRed 3 ∧
      shellRedDiff 7 q₂ 2 ≠ shellRedDiff 7 q₃ 2 := by
  intro q₂ q₃
  have h2 := checkFirstUsefulRow_sound 7 2 2 1 5 (by decide) (by decide) (by decide) (by decide)
  have h3 := checkFirstUsefulRow_sound 7 3 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have hr2 : shellRedDiff 7 q₂ 2 = symModeRed 1 - symModeRed 5 :=
    shellRedDiff_eq_sub_symModeRed 7 q₂ 2 h2.2.1 h2.2.2
  have hr3 : shellRedDiff 7 q₃ 2 = symModeRed 1 - symModeRed 3 :=
    shellRedDiff_eq_sub_symModeRed 7 q₃ 2 h3.2.1 h3.2.2
  refine ⟨hr2, hr3, ?_⟩
  rw [hr2, hr3]
  intro heq
  have h53 : symModeRed 5 = symModeRed 3 := sub_right_inj.mp heq
  exact symModeRed_ne (by decide) h53

/-- **Example (`§2.4`, `L(5, 2)` first useful residue).** -/
theorem example_L52_canonical :
    let q₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    IsFirstUsefulLevel 5 q₂ 1 ∧
      shellCharPos 5 q₂ 1 = symMode 1 ∧
      shellCharNeg 5 q₂ 1 = symMode 3 ∧
      shellCharDiff 5 q₂ 1 = symMode 1 - symMode 3 ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharDiff 5 q₂ 1) = 0 ∧
      shellRedDiff 5 q₂ 1 ≠ 0 := by
  intro q₂
  have h := checkFirstUsefulRow_sound 5 2 1 1 3 (by decide) (by decide) (by decide) (by decide)
  have hdiff : shellCharDiff 5 q₂ 1 = symMode 1 - symMode 3 := by
    rw [shellCharDiff_def, h.2.1, h.2.2]
    rfl
  have hr : shellRedDiff 5 q₂ 1 = symModeRed 1 - symModeRed 3 :=
    shellRedDiff_eq_sub_symModeRed 5 q₂ 1 h.2.1 h.2.2
  refine ⟨h.1, h.2.1, h.2.2, hdiff, ?_, ?_⟩
  · rw [hdiff]; exact example_L52_reduced_residue.1
  · rw [hr]; exact example_L52_reduced_residue.2

/-- **Proposition (`§2.4`, Arithmetic sensitivity of the first residue).**
At `p = 7`, `k = 2` is the first useful level for both `q = 2` and `q = 3`, and
`Δ̃_first(7, 2; u) ≠ Δ̃_first(7, 3; u)` in `R̃_spin`. -/
theorem arithmetic_sensitivity_first_residue :
    let q₂ : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let q₃ : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
    IsFirstUsefulLevel 7 q₂ 2 ∧ IsFirstUsefulLevel 7 q₃ 2 ∧
      shellRedDiff 7 q₂ 2 ≠ shellRedDiff 7 q₃ 2 := by
  intro q₂ q₃
  have h2 := checkFirstUsefulRow_sound 7 2 2 1 5 (by decide) (by decide) (by decide) (by decide)
  have h3 := checkFirstUsefulRow_sound 7 3 2 1 3 (by decide) (by decide) (by decide) (by decide)
  exact ⟨h2.1, h3.1, example_p7_q2_q3.2.2⟩

/-- Explicit list of all 28 `(p, q, k, mPos, mNeg)` rows of Table 2 (`Appendix A`). -/
def tableFirstUsefulRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (5, 2, 1, 1, 3), (5, 3, 1, 3, 1),
    (7, 2, 2, 1, 5), (7, 3, 2, 1, 3), (7, 4, 2, 3, 1), (7, 5, 2, 5, 1),
    (9, 2, 2, 1, 3), (9, 4, 2, 3, 5), (9, 5, 2, 5, 3), (9, 7, 2, 3, 1),
    (11, 2, 3, 1, 5), (11, 3, 3, 3, 1), (11, 4, 3, 1, 7), (11, 5, 3, 3, 5),
    (11, 6, 3, 5, 3), (11, 7, 3, 7, 1), (11, 8, 3, 1, 3), (11, 9, 3, 5, 1),
    (13, 2, 3, 1, 3), (13, 3, 4, 1, 3), (13, 4, 4, 1, 9), (13, 5, 2, 5, 1),
    (13, 6, 3, 5, 7), (13, 7, 3, 7, 5), (13, 8, 2, 1, 5), (13, 9, 4, 9, 1),
    (13, 10, 4, 3, 1), (13, 11, 3, 3, 1) ]

/-- **Appendix A Table 2 (`tab:first-useful-spin-fourier`).**
Verification of all 28 first-useful spin-Fourier residue rows for odd `5 ≤ p ≤ 13` and
`2 ≤ q ≤ p - 2` coprime to `p`. -/
theorem table_first_useful_all_28 :
    tableFirstUsefulRows.length = 28 ∧
      ∀ row ∈ tableFirstUsefulRows,
        ∃ (hq : Nat.Coprime row.2.1 row.1)
          (hmPos : 0 < row.2.2.2.1) (hmNeg : 0 < row.2.2.2.2),
          IsFirstUsefulLevel row.1 (@ZMod.unitOfCoprime row.1 row.2.1 hq) row.2.2.1 ∧
            shellCharPos row.1 (@ZMod.unitOfCoprime row.1 row.2.1 hq) row.2.2.1 =
              symMode ⟨row.2.2.2.1, hmPos⟩ ∧
            shellCharNeg row.1 (@ZMod.unitOfCoprime row.1 row.2.1 hq) row.2.2.1 =
              symMode ⟨row.2.2.2.2, hmNeg⟩ := by
  refine ⟨by decide, ?_⟩
  have hcond : tableFirstUsefulRows.all (fun r ↦
      (Nat.gcd r.2.1 r.1 == 1) && (0 < r.2.2.2.1) && (0 < r.2.2.2.2) &&
        checkFirstUsefulRow r) = true := by decide
  intro row hmem
  rw [List.all_eq_true] at hcond
  have hr := hcond row hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  rcases hr with ⟨⟨⟨hgcd, hmPos⟩, hmNeg⟩, hchk⟩
  have hq : Nat.Coprime row.2.1 row.1 := hgcd
  refine ⟨hq, hmPos, hmNeg, ?_⟩
  exact checkFirstUsefulRow_sound row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2
    hq hmPos hmNeg hchk

/-! ### Orientation sign rule and coordinate exchange (§2.5) -/

private theorem neg_snd_mem_pos_iff_neg (p : ℕ) (q : (ZMod p)ˣ)
    (k r : ℕ) (a : ℤ × ℤ) :
    (a.1, -a.2) ∈ posParityShell p (-q) k r ↔ a ∈ negParityShell p q k r := by
  simp only [mem_posParityShell, mem_negParityShell, odd_int_neg, spinOneNorm_neg_snd,
    Units.val_neg, Int.cast_neg]
  constructor
  · rintro ⟨h1, h2, hcong, hnorm, hpar⟩
    have hpar' : signParity a % 2 = r % 2 := by
      have hs := signParity_neg_snd h2
      omega
    refine ⟨h1, h2, ?_, hnorm, hpar'⟩
    calc (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p)
        = (a.1 : ZMod p) + -(q : ZMod p) * -(a.2 : ZMod p) := by ring
      _ = 0 := hcong
  · rintro ⟨h1, h2, hcong, hnorm, hpar⟩
    have hpar' : signParity (a.1, -a.2) % 2 = (r + 1) % 2 := by
      have hs := signParity_neg_snd h2
      omega
    refine ⟨h1, h2, ?_, hnorm, hpar'⟩
    calc (a.1 : ZMod p) + -(q : ZMod p) * -(a.2 : ZMod p)
        = (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) := by ring
      _ = 0 := hcong

private theorem neg_snd_mem_neg_iff_pos (p : ℕ) (q : (ZMod p)ˣ)
    (k r : ℕ) (a : ℤ × ℤ) :
    (a.1, -a.2) ∈ negParityShell p (-q) k r ↔ a ∈ posParityShell p q k r := by
  have h := neg_snd_mem_pos_iff_neg p (-q) k r (a.1, -a.2)
  rw [neg_neg, neg_neg] at h
  exact h.symm

/-- **Proposition (`§2.5`, Orientation sign rule).**
Under `q ↦ -q`, positive and negative parity shells interchange, giving
`χ_k^+(p, -q; u) = χ_k^-(p, q; u)`, `χ_k^-(p, -q; u) = χ_k^+(p, q; u)`,
`Δ_k(p, -q; u) = -Δ_k(p, q; u)`, and `Δ̃_k(p, -q; u) = -Δ̃_k(p, q; u)`. -/
theorem orientation_sign_rule (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    shellCharPos p (-q) k = shellCharNeg p q k ∧
      shellCharNeg p (-q) k = shellCharPos p q k ∧
      shellCharDiff p (-q) k = -shellCharDiff p q k ∧
      shellRedDiff p (-q) k = -shellRedDiff p q k := by
  have hpos : shellCharPos p (-q) k = shellCharNeg p q k := by
    rw [shellCharPos_def, shellCharNeg_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_bij (fun a _ ↦ (a.1, -a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' : ((a.1, -a.2).1, -(a.1, -a.2).2) ∈ posParityShell p (-q) k r := by
        simpa using ha
      exact (neg_snd_mem_pos_iff_neg p q k r (a.1, -a.2)).mp ha'
    · intro a₁ _ a₂ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext h'.1 (neg_inj.mp h'.2)
    · intro b hb
      refine ⟨(b.1, -b.2), (neg_snd_mem_pos_iff_neg p q k r b).mpr hb, by simp⟩
    · intro a _; rfl
  have hneg : shellCharNeg p (-q) k = shellCharPos p q k := by
    rw [shellCharNeg_def, shellCharPos_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_bij (fun a _ ↦ (a.1, -a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' : ((a.1, -a.2).1, -(a.1, -a.2).2) ∈ negParityShell p (-q) k r := by
        simpa using ha
      exact (neg_snd_mem_neg_iff_pos p q k r (a.1, -a.2)).mp ha'
    · intro a₁ _ a₂ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext h'.1 (neg_inj.mp h'.2)
    · intro b hb
      refine ⟨(b.1, -b.2), (neg_snd_mem_neg_iff_pos p q k r b).mpr hb, by simp⟩
    · intro a _; rfl
  have hdiff : shellCharDiff p (-q) k = -shellCharDiff p q k := by
    rw [shellCharDiff_def, shellCharDiff_def, hpos, hneg]
    ring
  have hred : shellRedDiff p (-q) k = -shellRedDiff p q k := by
    rw [shellRedDiff_def, shellRedDiff_def, ← map_neg]
    congr 1
    exact Subtype.ext hdiff
  exact ⟨hpos, hneg, hdiff, hred⟩

private theorem swap_mem_pos_iff (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    (a.2, a.1) ∈ posParityShell p q⁻¹ k r ↔ a ∈ posParityShell p q k r := by
  simp only [mem_posParityShell, spinOneNorm_swap, signParity_swap]
  have hcong : ((a.2 : ZMod p) + ((q⁻¹ : (ZMod p)ˣ) : ZMod p) * (a.1 : ZMod p) = 0) ↔
      ((a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0) := by
    constructor
    · intro h
      have h1 := congrArg (fun z : ZMod p ↦ (q : ZMod p) * z) h
      simp only [mul_add, mul_zero, ← mul_assoc] at h1
      have hqq : ((q : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
        have hv := congrArg Units.val (mul_inv_cancel q)
        simp only [Units.val_mul, Units.val_one] at hv
        exact hv
      rw [hqq, one_mul, add_comm] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun z : ZMod p ↦ ((q⁻¹ : (ZMod p)ˣ) : ZMod p) * z) h
      simp only [mul_add, mul_zero, ← mul_assoc] at h1
      have hqq : (((q⁻¹ : (ZMod p)ˣ) : ZMod p) * (q : ZMod p)) = 1 := by
        have hv := congrArg Units.val (inv_mul_cancel q)
        simp only [Units.val_mul, Units.val_one] at hv
        exact hv
      rw [hqq, one_mul, add_comm] at h1
      exact h1
  rw [hcong]
  exact ⟨fun ⟨h2, h1, hc⟩ ↦ ⟨h1, h2, hc⟩, fun ⟨h1, h2, hc⟩ ↦ ⟨h2, h1, hc⟩⟩

private theorem swap_mem_neg_iff (p : ℕ) (q : (ZMod p)ˣ) (k r : ℕ) (a : ℤ × ℤ) :
    (a.2, a.1) ∈ negParityShell p q⁻¹ k r ↔ a ∈ negParityShell p q k r := by
  simp only [mem_negParityShell, spinOneNorm_swap, signParity_swap]
  have hcong : ((a.2 : ZMod p) + ((q⁻¹ : (ZMod p)ˣ) : ZMod p) * (a.1 : ZMod p) = 0) ↔
      ((a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0) := by
    constructor
    · intro h
      have h1 := congrArg (fun z : ZMod p ↦ (q : ZMod p) * z) h
      simp only [mul_add, mul_zero, ← mul_assoc] at h1
      have hqq : ((q : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
        have hv := congrArg Units.val (mul_inv_cancel q)
        simp only [Units.val_mul, Units.val_one] at hv
        exact hv
      rw [hqq, one_mul, add_comm] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun z : ZMod p ↦ ((q⁻¹ : (ZMod p)ˣ) : ZMod p) * z) h
      simp only [mul_add, mul_zero, ← mul_assoc] at h1
      have hqq : (((q⁻¹ : (ZMod p)ˣ) : ZMod p) * (q : ZMod p)) = 1 := by
        have hv := congrArg Units.val (inv_mul_cancel q)
        simp only [Units.val_mul, Units.val_one] at hv
        exact hv
      rw [hqq, one_mul, add_comm] at h1
      exact h1
  rw [hcong]
  exact ⟨fun ⟨h2, h1, hc⟩ ↦ ⟨h1, h2, hc⟩, fun ⟨h1, h2, hc⟩ ↦ ⟨h2, h1, hc⟩⟩

private theorem zmod7_two_inv :
    (ZMod.unitOfCoprime 2 (by decide) : (ZMod 7)ˣ)⁻¹ = ZMod.unitOfCoprime 4 (by decide) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  decide

/-- **Proposition (`§2.5`, Action-dependence under coordinate exchange).**
Replacing `q` by `q⁻¹` exchanges the two variables in `Δ̂_k`, preserves the ordinary positive
and negative Dirac dimensions (`u = 1`), and need not preserve the fixed-`z₁` residue
`Δ̃_k(p, q; u)` (witnessed by `p = 7, q = 2, q⁻¹ = 4` at `k = 2`). -/
theorem action_dependence_coord_exchange (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    bivarShellCharDiff p q⁻¹ k = LaurentPolynomial.swapXY (bivarShellCharDiff p q k) ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q⁻¹ k) =
        LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q⁻¹ k) =
        LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) ∧
      ∃ (q₂ : (ZMod 7)ˣ),
        shellRedDiff 7 q₂ 2 ≠ shellRedDiff 7 q₂⁻¹ 2 := by
  have hbpos :
      bivarShellCharPos p q⁻¹ k = LaurentPolynomial.swapXY (bivarShellCharPos p q k) := by
    rw [bivarShellCharPos_def, bivarShellCharPos_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_bij (fun a _ ↦ (a.2, a.1)) ?_ ?_ ?_ ?_
    · intro a ha; exact (swap_mem_pos_iff p q k r (a.2, a.1)).mp (by simpa using ha)
    · intro a₁ _ a₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro b hb; refine ⟨(b.2, b.1), (swap_mem_pos_iff p q k r b).mpr hb, by simp⟩
    · intro a _; simp
  have hbneg :
      bivarShellCharNeg p q⁻¹ k = LaurentPolynomial.swapXY (bivarShellCharNeg p q k) := by
    rw [bivarShellCharNeg_def, bivarShellCharNeg_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_bij (fun a _ ↦ (a.2, a.1)) ?_ ?_ ?_ ?_
    · intro a ha; exact (swap_mem_neg_iff p q k r (a.2, a.1)).mp (by simpa using ha)
    · intro a₁ _ a₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro b hb; refine ⟨(b.2, b.1), (swap_mem_neg_iff p q k r b).mpr hb, by simp⟩
    · intro a _; simp
  have hbd :
      bivarShellCharDiff p q⁻¹ k = LaurentPolynomial.swapXY (bivarShellCharDiff p q k) := by
    rw [bivarShellCharDiff_def, bivarShellCharDiff_def, map_sub, hbpos, hbneg]
  have hdpos : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q⁻¹ k) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k) := by
    simp only [shellCharPos_def, map_sum, LaurentPolynomial.eval₂_T, one_zpow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_bij (fun a _ ↦ (a.2, a.1)) ?_ ?_ ?_ ?_
    · intro a ha; exact (swap_mem_pos_iff p q k r (a.2, a.1)).mp (by simpa using ha)
    · intro a₁ _ a₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro b hb; refine ⟨(b.2, b.1), (swap_mem_pos_iff p q k r b).mpr hb, by simp⟩
    · intro _ _; rfl
  have hdneg : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q⁻¹ k) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k) := by
    simp only [shellCharNeg_def, map_sum, LaurentPolynomial.eval₂_T, one_zpow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_bij (fun a _ ↦ (a.2, a.1)) ?_ ?_ ?_ ?_
    · intro a ha; exact (swap_mem_neg_iff p q k r (a.2, a.1)).mp (by simpa using ha)
    · intro a₁ _ a₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro b hb; refine ⟨(b.2, b.1), (swap_mem_neg_iff p q k r b).mpr hb, by simp⟩
    · intro _ _; rfl
  refine ⟨hbd, hdpos, hdneg, ?_⟩
  let q₂ : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have h2 := checkFirstUsefulRow_sound 7 2 2 1 5 (by decide) (by decide) (by decide) (by decide)
  have h4 := checkFirstUsefulRow_sound 7 4 2 3 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨q₂, ?_⟩
  rw [show q₂⁻¹ = ZMod.unitOfCoprime 4 (by decide) from zmod7_two_inv]
  have hr2 : shellRedDiff 7 q₂ 2 = symModeRed 1 - symModeRed 5 :=
    shellRedDiff_eq_sub_symModeRed 7 q₂ 2 h2.2.1 h2.2.2
  have hr4 : shellRedDiff 7 (ZMod.unitOfCoprime 4 (by decide)) 2 =
      symModeRed 3 - symModeRed 1 :=
    shellRedDiff_eq_sub_symModeRed 7 (ZMod.unitOfCoprime 4 (by decide)) 2 h4.2.1 h4.2.2
  rw [hr2, hr4]
  intro heq
  have hcoeff := congrArg (fun x ↦ rspinReducedEquiv x 5) heq
  simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, rspinReducedEquiv_symModeRed,
    Finsupp.single_apply] at hcoeff
  norm_num at hcoeff

end Papers.arxiv_2606_06403
