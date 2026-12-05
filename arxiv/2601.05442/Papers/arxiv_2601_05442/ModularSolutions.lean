module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Alexis Gonzales, Alejandro
   Rodriguez, Israel Wilbur, "Bounds on Arithmetic Rainbow Ramsey Multiplicities",
   arXiv:2601.05442, https://arxiv.org/abs/2601.05442. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2601_05442.Defs

/-!
# Modular Linear Equations and Solution Counts over $\mathbb{Z}_n$ (`arXiv:2601.05442`, Section 2)

This module formalizes the number-theoretic prerequisites and the solution count over
$\mathbb{Z}_n$ from Section 2 of *Bounds on Arithmetic Rainbow Ramsey Multiplicities*
(`arXiv:2601.05442v1`, `arXiv_rainbow_ramsey.tex:349-397`):

* `thm_nt_1_int` and `thm_nt_1_zmod`: solvability criterion for the linear congruence
  $a x \equiv b \pmod n$ (`arXiv_rainbow_ramsey.tex:352-354`).
* `thm_nt_2_iff` and `thm_nt_2`: Bézout solvability criterion for the linear Diophantine equation
  $a x + b y = c$ (`arXiv_rainbow_ramsey.tex:356-358`).
* `thm_nt_3_range` and `thm_nt_3_zmod`: exact count $\gcd(a, n)$ of solutions to
  $a x \equiv b \pmod n$ in $\{0, 1, \dots, n - 1\}$ and $\mathbb{Z}_n$ when a solution exists
  (`arXiv_rainbow_ramsey.tex:360-362`).
* `exists_z_solutionsZMod_iff`, `card_z_solutionsZMod`, `exists_y_dvd_iff`,
  `card_x_gcd_dvd`, `card_y_dvd_of_gcd_dvd`, `card_xy_solutionsZMod`, and `card_solutionsZMod`:
  the step-by-step proof that $|T_{\mathbb{Z}_n}(E)| = n^2$ for any reduced 3-term equation
  $a x + b y = c z$ with $\gcd(a, b, c) = 1$ (`arXiv_rainbow_ramsey.tex:364-397`).

## Main declarations

* `Papers.arxiv_2601_05442.thm_nt_1_int`
* `Papers.arxiv_2601_05442.thm_nt_1_zmod`
* `Papers.arxiv_2601_05442.thm_nt_2_iff`
* `Papers.arxiv_2601_05442.thm_nt_2`
* `Papers.arxiv_2601_05442.thm_nt_3_range`
* `Papers.arxiv_2601_05442.thm_nt_3_zmod`
* `Papers.arxiv_2601_05442.exists_z_solutionsZMod_iff`
* `Papers.arxiv_2601_05442.card_z_solutionsZMod`
* `Papers.arxiv_2601_05442.exists_y_dvd_iff`
* `Papers.arxiv_2601_05442.card_x_gcd_dvd`
* `Papers.arxiv_2601_05442.card_y_dvd_of_gcd_dvd`
* `Papers.arxiv_2601_05442.card_xy_solutionsZMod`
* `Papers.arxiv_2601_05442.card_solutionsZMod`
* `Papers.arxiv_2601_05442.card_solutionsZMod_unitCoeffEq`
* `Papers.arxiv_2601_05442.card_solutionsZMod_apEq`
* `Papers.arxiv_2601_05442.card_solutionsZMod_schurEq`
-/

public section

namespace Papers.arxiv_2601_05442

open Finset

/-! ### Elementary Number Theory Results (`arXiv_rainbow_ramsey.tex:352-362`) -/

/-- Two-variable linear Diophantine solvability criterion: there exist integers $x, y$ such that
$a x + b y = c$ if and only if $\gcd(a, b) \mid c$ (`arXiv_rainbow_ramsey.tex:356-358`). -/
theorem thm_nt_2_iff (a b c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    rw [Int.gcd_eq_gcd_ab a b]
    ring

/-- Given integers $a, b, c$ with $a$ and $b$ not both $0$, $\gcd(a, b) > 0$ and there exist
integers $x, y$ satisfying $a x + b y = c$ if and only if $\gcd(a, b) \mid c$
(`arXiv_rainbow_ramsey.tex:356-358`). -/
theorem thm_nt_2 (a b c : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < Int.gcd a b ∧ ((∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c) := by
  refine ⟨Nat.pos_of_ne_zero ?_, thm_nt_2_iff a b c⟩
  intro h
  rcases Int.gcd_eq_zero_iff.mp h with ⟨ha, hb⟩
  exact hab.elim (fun hna => hna ha) (fun hnb => hnb hb)

/-- The congruence $a x \equiv b \pmod n$ is solvable in integers if and only if
$\gcd(a, n) \mid b$ (`arXiv_rainbow_ramsey.tex:352-354`). -/
theorem thm_nt_1_int (a b : ℤ) (n : ℕ) :
    (∃ x : ℤ, a * x ≡ b [ZMOD (n : ℤ)]) ↔ (Int.gcd a (n : ℤ) : ℤ) ∣ b := by
  rw [← thm_nt_2_iff a (n : ℤ) b]
  constructor
  · rintro ⟨x, hx⟩
    rcases Int.modEq_iff_dvd.mp hx with ⟨y, hy⟩
    refine ⟨x, y, ?_⟩
    linarith
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, Int.modEq_iff_dvd.mpr ⟨y, ?_⟩⟩
    linarith

/-- Solvability of a linear congruence $(a : \mathbb{Z}_n) x = w$ in $\mathbb{Z}_n$ in terms of
divisibility by $\gcd(a, n)$ (`arXiv_rainbow_ramsey.tex:352-354`). -/
theorem exists_mul_eq_zmod_iff (a n : ℕ) [NeZero n] (w : ZMod n) :
    (∃ x : ZMod n, (a : ZMod n) * x = w) ↔ Nat.gcd a n ∣ w.val := by
  have hgcd : (Int.gcd (a : ℤ) (n : ℤ) : ℤ) = (Nat.gcd a n : ℤ) := by
    simp [Int.gcd]
  rw [← Int.ofNat_dvd, ← hgcd, ← thm_nt_1_int (a : ℤ) (w.val : ℤ) n]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x.val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hx
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod n), ?_⟩
    have hx' := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hx
    push_cast at hx'
    simpa [ZMod.natCast_zmod_val] using hx'

/-- The congruence $a x \equiv b \pmod n$ is solvable in $\mathbb{Z}_n$ if and only if
$\gcd(a, n) \mid b$ (`arXiv_rainbow_ramsey.tex:352-354`). -/
theorem thm_nt_1_zmod (a b n : ℕ) [NeZero n] :
    (∃ x : ZMod n, (a : ZMod n) * x = (b : ZMod n)) ↔ Nat.gcd a n ∣ b := by
  rw [exists_mul_eq_zmod_iff a n (b : ZMod n), ZMod.val_natCast]
  exact Nat.dvd_mod_iff (Nat.gcd_dvd_right a n)

/-! ### Counting Solutions to Linear Congruences (`arXiv_rainbow_ramsey.tex:360-362`) -/

private theorem card_filter_dvd_range (m g : ℕ) (hm : 0 < m) :
    ((Finset.range (g * m)).filter (fun k => m ∣ k)).card = g := by
  have heq : (Finset.range (g * m)).filter (fun k => m ∣ k) =
      (Finset.range g).image (fun j => j * m) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, j, rfl⟩
      refine ⟨j, ?_, Nat.mul_comm j m⟩
      have hjm : j * m < g * m := by simpa [Nat.mul_comm] using hk
      exact Nat.lt_of_mul_lt_mul_right hjm
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hj hm, ⟨j, Nat.mul_comm j m⟩⟩
  rw [heq, card_image_of_injective, card_range]
  intro j₁ j₂ h
  exact Nat.eq_of_mul_eq_mul_right hm h

private theorem card_zmod_val_eq_card_range (n : ℕ) [NeZero n]
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : ZMod n => P x.val)).card =
      ((Finset.range n).filter P).card := by
  refine Finset.card_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), hx⟩
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective n h
  · intro k hk
    rcases mem_filter.mp hk with ⟨hkr, hP⟩
    have hlt : k < n := mem_range.mp hkr
    refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hlt⟩
    simp [ZMod.val_natCast_of_lt hlt, hP]

private theorem dvd_mul_iff_div_gcd_dvd (a : ℤ) (n : ℕ) (hn : 0 < n) (z : ℤ) :
    (n : ℤ) ∣ a * z ↔ ((n / Int.gcd a (n : ℤ) : ℕ) : ℤ) ∣ z := by
  set g : ℕ := Int.gcd a (n : ℤ)
  set m : ℕ := n / g
  have hgdvd_n : g ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right a (n : ℤ))
  have hgm : g * m = n := Nat.mul_div_cancel' hgdvd_n
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    rw [hg0, zero_mul] at hgm
    omega
  have hgm_int : (n : ℤ) = (g : ℤ) * (m : ℤ) := by
    exact_mod_cast hgm.symm
  constructor
  · rintro ⟨k, hk⟩
    have hbez : (g : ℤ) = a * Int.gcdA a (n : ℤ) + (n : ℤ) * Int.gcdB a (n : ℤ) :=
      Int.gcd_eq_gcd_ab a (n : ℤ)
    have hgz : (g : ℤ) * z =
        (g : ℤ) * ((m : ℤ) * (k * Int.gcdA a (n : ℤ) + z * Int.gcdB a (n : ℤ))) := by
      calc
        (g : ℤ) * z = (a * Int.gcdA a (n : ℤ) + (n : ℤ) * Int.gcdB a (n : ℤ)) * z := by
          rw [← hbez]
        _ = (a * z) * Int.gcdA a (n : ℤ) + (n : ℤ) * z * Int.gcdB a (n : ℤ) := by ring
        _ = (g : ℤ) * ((m : ℤ) * (k * Int.gcdA a (n : ℤ) + z * Int.gcdB a (n : ℤ))) := by
          rw [hk, hgm_int]; ring
    have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    exact ⟨k * Int.gcdA a (n : ℤ) + z * Int.gcdB a (n : ℤ), mul_left_cancel₀ hg_ne hgz⟩
  · rintro ⟨k, rfl⟩
    rcases Int.gcd_dvd_left a (n : ℤ) with ⟨a', ha'⟩
    refine ⟨a' * k, ?_⟩
    calc
      a * ((m : ℤ) * k) = ((g : ℤ) * a') * ((m : ℤ) * k) := by rw [← ha']
      _ = ((g : ℤ) * (m : ℤ)) * (a' * k) := by ring
      _ = (n : ℤ) * (a' * k) := by rw [← hgm_int]

private theorem card_zmod_intCast_mul_eq (a : ℤ) (n : ℕ) [NeZero n] (w : ZMod n)
    (hsol : ∃ x : ZMod n, (a : ZMod n) * x = w) :
    (Finset.univ.filter (fun x : ZMod n => (a : ZMod n) * x = w)).card =
      Int.gcd a (n : ℤ) := by
  rcases hsol with ⟨x₀, rfl⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hbij :
      (Finset.univ.filter (fun x : ZMod n => (a : ZMod n) * x = (a : ZMod n) * x₀)).card =
        (Finset.univ.filter (fun y : ZMod n => (a : ZMod n) * y = 0)).card := by
    refine Finset.card_bij (fun (x : ZMod n) _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [mul_sub, hx, sub_self]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y + x₀, ?_, add_sub_cancel_right y x₀⟩
      simp [mul_add, hy]
  rw [hbij]
  set g : ℕ := Int.gcd a (n : ℤ)
  set m : ℕ := n / g
  have hgdvd_n : g ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right a (n : ℤ))
  have hgm : g * m = n := Nat.mul_div_cancel' hgdvd_n
  have hm_pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    rw [hm0, mul_zero] at hgm
    omega
  have hfilter :
      Finset.univ.filter (fun y : ZMod n => (a : ZMod n) * y = 0) =
        Finset.univ.filter (fun y : ZMod n => m ∣ y.val) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    have hycast : (a : ZMod n) * y = ((a * (y.val : ℤ) : ℤ) : ZMod n) := by
      push_cast
      simp
    rw [hycast, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_mul_iff_div_gcd_dvd a n hn (y.val : ℤ),
      Int.ofNat_dvd]
  rw [hfilter, card_zmod_val_eq_card_range, ← hgm]
  exact card_filter_dvd_range m g hm_pos

/-- If $a x \equiv b \pmod n$ has a solution, then there are $\gcd(a, n)$ solutions in
$\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:360-362`). -/
theorem card_mul_eq_zmod (a n : ℕ) [NeZero n] (w : ZMod n)
    (hsol : ∃ x : ZMod n, (a : ZMod n) * x = w) :
    (Finset.univ.filter (fun x : ZMod n => (a : ZMod n) * x = w)).card = Nat.gcd a n := by
  have h := card_zmod_intCast_mul_eq (a : ℤ) n w (by simpa using hsol)
  simpa [Int.gcd] using h

/-- If $a x \equiv b \pmod n$ has a solution in $\mathbb{Z}_n$, then there are exactly
$\gcd(a, n)$ solutions $x \in \mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:360-362`). -/
theorem thm_nt_3_zmod (a b n : ℕ) [NeZero n]
    (hsol : ∃ x : ZMod n, (a : ZMod n) * x = (b : ZMod n)) :
    (Finset.univ.filter (fun x : ZMod n => (a : ZMod n) * x = (b : ZMod n))).card =
      Nat.gcd a n :=
  card_mul_eq_zmod a n (b : ZMod n) hsol

/-- If $a x \equiv b \pmod n$ has a solution, then there are $\gcd(a, n)$ solutions in
$\{0, 1, \dots, n - 1\}$ (`arXiv_rainbow_ramsey.tex:360-362`). -/
theorem thm_nt_3_range (a b : ℤ) (n : ℕ) (hn : 0 < n)
    (hsol : ∃ x : ℤ, a * x ≡ b [ZMOD (n : ℤ)]) :
    ((Finset.range n).filter (fun x : ℕ => a * (x : ℤ) ≡ b [ZMOD (n : ℤ)])).card =
      Int.gcd a (n : ℤ) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [← card_zmod_val_eq_card_range n (fun x : ℕ => a * (x : ℤ) ≡ b [ZMOD (n : ℤ)])]
  have hfilter :
      Finset.univ.filter (fun x : ZMod n => a * (x.val : ℤ) ≡ b [ZMOD (n : ℤ)]) =
        Finset.univ.filter (fun x : ZMod n => (a : ZMod n) * x = (b : ZMod n)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp
  rw [hfilter]
  rcases hsol with ⟨x₀, hx₀⟩
  refine card_zmod_intCast_mul_eq a n (b : ZMod n) ⟨(x₀ : ZMod n), ?_⟩
  have hx₀' := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hx₀
  push_cast at hx₀'
  exact hx₀'

/-! ### Counting Solutions to $a x + b y = c z$ in $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:364-397`) -/

/-- For fixed $x, y \in \mathbb{Z}_n$, there exists $z \in \mathbb{Z}_n$ such that
$a x + b y = c z$ in $\mathbb{Z}_n$ if and only if $\gcd(c, n) \mid a x + b y$
(`arXiv_rainbow_ramsey.tex:373-376`, Equation (5)). -/
theorem exists_z_solutionsZMod_iff (E : ThreeTermEq) (n : ℕ) [NeZero n] (x y : ZMod n) :
    (∃ z : ZMod n, (E.a : ZMod n) * x + (E.b : ZMod n) * y = (E.c : ZMod n) * z) ↔
      Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val := by
  have hcast : ((E.a * x.val + E.b * y.val : ℕ) : ZMod n) =
      (E.a : ZMod n) * x + (E.b : ZMod n) * y := by
    push_cast
    simp
  rw [← thm_nt_1_zmod E.c (E.a * x.val + E.b * y.val) n, hcast]
  simp only [eq_comm]

/-- When $\gcd(c, n) \mid a x + b y$, there are exactly $\gcd(c, n)$ elements $z \in \mathbb{Z}_n$
satisfying $a x + b y = c z$ in $\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:395-396`). -/
theorem card_z_solutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n] (x y : ZMod n)
    (hdvd : Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val) :
    (Finset.univ.filter (fun z : ZMod n =>
      (E.a : ZMod n) * x + (E.b : ZMod n) * y = (E.c : ZMod n) * z)).card =
      Nat.gcd E.c n := by
  have hsol : ∃ z : ZMod n, (E.c : ZMod n) * z = (E.a : ZMod n) * x + (E.b : ZMod n) * y := by
    simpa only [eq_comm] using (exists_z_solutionsZMod_iff E n x y).mpr hdvd
  have hfilter :
      Finset.univ.filter (fun z : ZMod n =>
        (E.a : ZMod n) * x + (E.b : ZMod n) * y = (E.c : ZMod n) * z) =
      Finset.univ.filter (fun z : ZMod n =>
        (E.c : ZMod n) * z = (E.a : ZMod n) * x + (E.b : ZMod n) * y) := by
    ext z
    simp [eq_comm]
  rw [hfilter]
  exact card_mul_eq_zmod E.c n ((E.a : ZMod n) * x + (E.b : ZMod n) * y) hsol

/-- With $d = \gcd(c, n)$, the condition $d \mid a x + b y$ is equivalent to the congruence
$-b y \equiv a x \pmod d$ (`arXiv_rainbow_ramsey.tex:378-392`, Equations (6)–(7)). -/
theorem dvd_add_iff_neg_mul_modEq (E : ThreeTermEq) (n : ℕ) (x y : ZMod n) :
    Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val ↔
      -(E.b : ℤ) * (y.val : ℤ) ≡ (E.a : ℤ) * (x.val : ℤ) [ZMOD (Nat.gcd E.c n : ℤ)] := by
  rw [Int.modEq_iff_dvd, ← Int.ofNat_dvd]
  have hring : (E.a : ℤ) * (x.val : ℤ) - -(E.b : ℤ) * (y.val : ℤ) =
      ((E.a * x.val + E.b * y.val : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hring]

/-- For fixed $x \in \mathbb{Z}_n$ and $d = \gcd(c, n)$, there exists $y \in \mathbb{Z}_n$ such
that $d \mid a x + b y$ if and only if $\gcd(b, d) \mid a x$
(`arXiv_rainbow_ramsey.tex:384`). -/
theorem exists_y_dvd_iff_gcd_dvd_mul (E : ThreeTermEq) (n : ℕ) [NeZero n] (x : ZMod n) :
    (∃ y : ZMod n, Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val) ↔
      Nat.gcd E.b (Nat.gcd E.c n) ∣ E.a * x.val := by
  set d : ℕ := Nat.gcd E.c n
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right E.c n
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n hn
  have hd_le_n : d ≤ n := Nat.le_of_dvd hn hd_dvd_n
  constructor
  · rintro ⟨y, hy⟩
    have hbd_d : Nat.gcd E.b d ∣ E.a * x.val + E.b * y.val :=
      dvd_trans (Nat.gcd_dvd_right E.b d) hy
    have hbd_b : Nat.gcd E.b d ∣ E.b * y.val :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left E.b d) y.val
    exact (Nat.dvd_add_iff_left hbd_b).mpr hbd_d
  · intro hdiv
    have hgcd : (Int.gcd (-(E.b : ℤ)) (d : ℤ) : ℤ) = (Nat.gcd E.b d : ℤ) := by
      simp [Int.gcd]
    have hdiv_int : (Int.gcd (-(E.b : ℤ)) (d : ℤ) : ℤ) ∣ (E.a : ℤ) * (x.val : ℤ) := by
      rw [hgcd]
      exact_mod_cast hdiv
    rcases (thm_nt_1_int (-(E.b : ℤ)) ((E.a : ℤ) * (x.val : ℤ)) d).mpr hdiv_int with ⟨y₀, hy₀⟩
    have hd_int_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_pos
    set k : ℕ := (y₀ % (d : ℤ)).toNat
    have hk_int : (k : ℤ) = y₀ % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg y₀ (ne_of_gt hd_int_pos))
    have hk_lt_d : k < d := by
      rw [← Nat.cast_lt (α := ℤ), hk_int]
      exact Int.emod_lt_of_pos y₀ hd_int_pos
    have hk_lt_n : k < n := lt_of_lt_of_le hk_lt_d hd_le_n
    refine ⟨(k : ZMod n), ?_⟩
    rw [dvd_add_iff_neg_mul_modEq, ZMod.val_natCast_of_lt hk_lt_n, hk_int]
    have hmod : y₀ % (d : ℤ) ≡ y₀ [ZMOD (d : ℤ)] := Int.mod_modEq y₀ (d : ℤ)
    exact (hmod.mul_left (-(E.b : ℤ))).trans hy₀

/-- When $E$ is reduced ($\gcd(a, b, c) = 1$) and $d = \gcd(c, n)$, the coefficient $a$ and
$\gcd(b, d)$ are relatively prime (`arXiv_rainbow_ramsey.tex:385-386`). -/
theorem coprime_a_gcd_b_gcd_c (E : ThreeTermEq) (n : ℕ) (hred : E.IsReduced) :
    Nat.Coprime E.a (Nat.gcd E.b (Nat.gcd E.c n)) := by
  rw [Nat.Coprime, ← Nat.dvd_one, ← (ThreeTermEq.isReduced_def E).mp hred]
  refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_) ?_
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))

/-- Assuming $\gcd(a, b, c) = 1$ and $d = \gcd(c, n)$, there exists $y \in \mathbb{Z}_n$ such that
$d \mid a x + b y$ if and only if $\gcd(b, d) \mid x$
(`arXiv_rainbow_ramsey.tex:384-386`). -/
theorem exists_y_dvd_iff (E : ThreeTermEq) (n : ℕ) [NeZero n]
    (hred : E.IsReduced) (x : ZMod n) :
    (∃ y : ZMod n, Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val) ↔
      Nat.gcd E.b (Nat.gcd E.c n) ∣ x.val := by
  rw [exists_y_dvd_iff_gcd_dvd_mul]
  constructor
  · exact (coprime_a_gcd_b_gcd_c E n hred).symm.dvd_of_dvd_mul_left
  · intro hx
    exact dvd_mul_of_dvd_right hx E.a

/-- The number of $x \in \mathbb{Z}_n$ that are multiples of $\gcd(b, \gcd(c, n))$ is
$n / \gcd(b, \gcd(c, n))$ (`arXiv_rainbow_ramsey.tex:387-388`). -/
theorem card_x_gcd_dvd (E : ThreeTermEq) (n : ℕ) [NeZero n] :
    (Finset.univ.filter (fun x : ZMod n =>
      Nat.gcd E.b (Nat.gcd E.c n) ∣ x.val)).card =
      n / Nat.gcd E.b (Nat.gcd E.c n) := by
  set m : ℕ := Nat.gcd E.b (Nat.gcd E.c n)
  have hm_dvd_n : m ∣ n :=
    dvd_trans (Nat.gcd_dvd_right E.b (Nat.gcd E.c n)) (Nat.gcd_dvd_right E.c n)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left E.b _) E.hb
  rw [card_zmod_val_eq_card_range]
  conv_lhs => rw [← Nat.div_mul_cancel hm_dvd_n]
  exact card_filter_dvd_range m (n / m) hm_pos

/-- Assuming $\gcd(a, b, c) = 1$ and $d = \gcd(c, n)$, the number of $x \in \mathbb{Z}_n$ for
which there exists $y \in \mathbb{Z}_n$ with $d \mid a x + b y$ is $n / \gcd(b, d)$
(`arXiv_rainbow_ramsey.tex:387-388`). -/
theorem card_x_exists_y_dvd (E : ThreeTermEq) (n : ℕ) [NeZero n] (hred : E.IsReduced) :
    (Finset.univ.filter (fun x : ZMod n =>
      ∃ y : ZMod n, Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val)).card =
      n / Nat.gcd E.b (Nat.gcd E.c n) := by
  simp_rw [exists_y_dvd_iff E n hred]
  exact card_x_gcd_dvd E n

/-- For each $x \in \mathbb{Z}_n$ with $\gcd(b, d) \mid x$ (where $d = \gcd(c, n)$), there are
$\gcd(b, d)$ solutions $y \in \{0, 1, \dots, d - 1\}$ to $-b y \equiv a x \pmod d$
(`arXiv_rainbow_ramsey.tex:389-393`, Equation (7)). -/
theorem card_y_range_d_of_gcd_dvd (E : ThreeTermEq) (n : ℕ) [NeZero n] (x : ZMod n)
    (hx : Nat.gcd E.b (Nat.gcd E.c n) ∣ x.val) :
    ((Finset.range (Nat.gcd E.c n)).filter (fun y : ℕ =>
      -(E.b : ℤ) * (y : ℤ) ≡ (E.a : ℤ) * (x.val : ℤ) [ZMOD (Nat.gcd E.c n : ℤ)])).card =
      Nat.gcd E.b (Nat.gcd E.c n) := by
  set d : ℕ := Nat.gcd E.c n
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right E.c n) hn
  have hgcd : Int.gcd (-(E.b : ℤ)) (d : ℤ) = Nat.gcd E.b d := by
    simp [Int.gcd]
  rw [thm_nt_3_range (-(E.b : ℤ)) ((E.a : ℤ) * (x.val : ℤ)) d hd_pos, hgcd]
  rw [thm_nt_1_int, hgcd]
  exact_mod_cast dvd_mul_of_dvd_right hx E.a

/-- For each $x \in \mathbb{Z}_n$ with $\gcd(b, d) \mid x$ (where $d = \gcd(c, n)$), there are
$\gcd(b, d) \cdot (n / d)$ elements $y \in \mathbb{Z}_n$ satisfying $d \mid a x + b y$
(`arXiv_rainbow_ramsey.tex:393-394`). -/
theorem card_y_dvd_of_gcd_dvd (E : ThreeTermEq) (n : ℕ) [NeZero n] (x : ZMod n)
    (hx : Nat.gcd E.b (Nat.gcd E.c n) ∣ x.val) :
    (Finset.univ.filter (fun y : ZMod n =>
      Nat.gcd E.c n ∣ E.a * x.val + E.b * y.val)).card =
      Nat.gcd E.b (Nat.gcd E.c n) * (n / Nat.gcd E.c n) := by
  set d : ℕ := Nat.gcd E.c n
  set q : ℕ := n / d
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right E.c n
  have hqd : q * d = n := Nat.div_mul_cancel hd_dvd_n
  have hq_pos : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hq0
    rw [hq0, zero_mul] at hqd
    omega
  rw [card_zmod_val_eq_card_range n (fun y : ℕ => d ∣ E.a * x.val + E.b * y)]
  have hfilter :
      (Finset.range n).filter (fun y : ℕ => d ∣ E.a * x.val + E.b * y) =
        (Finset.range n).filter (fun y : ℕ =>
          -((q * E.b : ℕ) : ℤ) * (y : ℤ) ≡ ((q * E.a : ℕ) : ℤ) * (x.val : ℤ) [ZMOD (n : ℤ)]) := by
    ext y
    simp only [mem_filter, and_congr_right_iff]
    intro _
    rw [← Nat.mul_dvd_mul_iff_left hq_pos, hqd, Int.modEq_iff_dvd, ← Int.ofNat_dvd]
    have hring : ((q * E.a : ℕ) : ℤ) * (x.val : ℤ) - -((q * E.b : ℕ) : ℤ) * (y : ℤ) =
        ((q * (E.a * x.val + E.b * y) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hring]
  rw [hfilter]
  have hgcd : Int.gcd (-((q * E.b : ℕ) : ℤ)) (n : ℤ) = Nat.gcd E.b d * q := by
    calc
      Int.gcd (-((q * E.b : ℕ) : ℤ)) (n : ℤ) = Nat.gcd (q * E.b) n := by
        rw [Int.neg_gcd]; rfl
      _ = Nat.gcd (q * E.b) (q * d) := by rw [hqd]
      _ = q * Nat.gcd E.b d := Nat.gcd_mul_left q E.b d
      _ = Nat.gcd E.b d * q := Nat.mul_comm q _
  rw [thm_nt_3_range (-((q * E.b : ℕ) : ℤ)) (((q * E.a : ℕ) : ℤ) * (x.val : ℤ)) n hn, hgcd]
  rw [thm_nt_1_int, hgcd]
  have hdiv : Nat.gcd E.b d * q ∣ (q * E.a) * x.val := by
    rw [Nat.mul_comm (Nat.gcd E.b d) q, Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left q (dvd_mul_of_dvd_right hx E.a)
  exact_mod_cast hdiv

private theorem card_filter_product {α β : Type*}
    (s : Finset α) (t : Finset β) (P : α × β → Prop) [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter (fun y => P (x, y))).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, card_eq_sum_ones]

/-- Assuming $\gcd(a, b, c) = 1$ and $d = \gcd(c, n)$, the number of pairs
$(x, y) \in \mathbb{Z}_n^2$ satisfying $d \mid a x + b y$ is $n^2 / d$
(`arXiv_rainbow_ramsey.tex:394-395`). -/
theorem card_xy_solutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n] (hred : E.IsReduced) :
    (Finset.univ.filter (fun p : ZMod n × ZMod n =>
      Nat.gcd E.c n ∣ E.a * p.1.val + E.b * p.2.val)).card =
      n ^ 2 / Nat.gcd E.c n := by
  set d : ℕ := Nat.gcd E.c n
  set m : ℕ := Nat.gcd E.b d
  have huniv : (Finset.univ : Finset (ZMod n × ZMod n)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [huniv, card_filter_product]
  have hfiber : ∀ x : ZMod n,
      (Finset.univ.filter (fun y : ZMod n => d ∣ E.a * x.val + E.b * y.val)).card =
        if m ∣ x.val then m * (n / d) else 0 := by
    intro x
    split_ifs with hx
    · exact card_y_dvd_of_gcd_dvd E n x hx
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ hy
      exact hx ((exists_y_dvd_iff E n hred x).mp ⟨y, hy⟩)
  simp_rw [hfiber, ← sum_filter, sum_const, smul_eq_mul]
  rw [card_x_gcd_dvd]
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right E.c n
  have hm_dvd_n : m ∣ n := dvd_trans (Nat.gcd_dvd_right E.b d) hd_dvd_n
  calc
    (n / m) * (m * (n / d)) = ((n / m) * m) * (n / d) := (Nat.mul_assoc _ _ _).symm
    _ = n * (n / d) := by rw [Nat.div_mul_cancel hm_dvd_n]
    _ = (n * n) / d := (Nat.mul_div_assoc n hd_dvd_n).symm
    _ = n ^ 2 / d := by rw [sq]

/-- There are $n^2$ solutions to $a x + b y = c z$ over $\mathbb{Z}_n$, assuming
$\gcd(a, b, c) = 1$ (`arXiv_rainbow_ramsey.tex:364-397`, Lemma 2.5). -/
theorem card_solutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n] (hred : E.IsReduced) :
    (solutionsZMod E n).card = n ^ 2 := by
  set d : ℕ := Nat.gcd E.c n
  have hbij :
      (solutionsZMod E n).card =
        (((Finset.univ : Finset (ZMod n × ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
          (fun p : (ZMod n × ZMod n) × ZMod n =>
            (E.a : ZMod n) * p.1.1 + (E.b : ZMod n) * p.1.2 = (E.c : ZMod n) * p.2)).card := by
    refine Finset.card_bij (fun (t : ZMod n × ZMod n × ZMod n) _ => ((t.1, t.2.1), t.2.2))
      ?_ ?_ ?_
    · intro t ht
      rcases mem_solutionsZMod.mp ht with hteq
      simp [hteq]
    · intro t₁ _ t₂ _ h
      rcases t₁ with ⟨x₁, y₁, z₁⟩
      rcases t₂ with ⟨x₂, y₂, z₂⟩
      cases h
      rfl
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp
      exact ⟨(p.1.1, p.1.2, p.2), mem_solutionsZMod.mpr hp, rfl⟩
  rw [hbij, card_filter_product]
  have hfiber : ∀ p : ZMod n × ZMod n,
      (Finset.univ.filter (fun z : ZMod n =>
        (E.a : ZMod n) * p.1 + (E.b : ZMod n) * p.2 = (E.c : ZMod n) * z)).card =
        if d ∣ E.a * p.1.val + E.b * p.2.val then d else 0 := by
    intro p
    split_ifs with hp
    · exact card_z_solutionsZMod E n p.1 p.2 hp
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro z _ hz
      exact hp ((exists_z_solutionsZMod_iff E n p.1 p.2).mp ⟨z, hz⟩)
  simp_rw [hfiber, ← sum_filter, sum_const, smul_eq_mul]
  rw [card_xy_solutionsZMod E n hred]
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right E.c n
  have hd_dvd_sq : d ∣ n ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left hd_dvd_n n
  exact Nat.div_mul_cancel hd_dvd_sq

/-- Special case of `card_solutionsZMod` for $x + y = c z$ (`unitCoeffEq c hc`). -/
@[simp]
theorem card_solutionsZMod_unitCoeffEq (c n : ℕ) [NeZero n] (hc : 0 < c) :
    (solutionsZMod (unitCoeffEq c hc) n).card = n ^ 2 :=
  card_solutionsZMod (unitCoeffEq c hc) n (isReduced_unitCoeffEq c hc)

/-- Special case of `card_solutionsZMod` for $x + y = 2 z$ (`apEq`). -/
@[simp]
theorem card_solutionsZMod_apEq (n : ℕ) [NeZero n] :
    (solutionsZMod apEq n).card = n ^ 2 :=
  card_solutionsZMod apEq n isReduced_apEq

/-- Special case of `card_solutionsZMod` for $x + y = z$ (`schurEq`). -/
@[simp]
theorem card_solutionsZMod_schurEq (n : ℕ) [NeZero n] :
    (solutionsZMod schurEq n).card = n ^ 2 :=
  card_solutionsZMod schurEq n isReduced_schurEq

end Papers.arxiv_2601_05442
