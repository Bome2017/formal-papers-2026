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
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2601_05442.Defs
public import Papers.arxiv_2601_05442.ModularSolutions

/-!
# Uncommonness of the Schur Equation $x + y = z$ over $\mathbb{Z}_n$ (`arXiv:2601.05442`, Section 3)

This module formalizes Section 3 (and Theorem 1.2) of
*Bounds on Arithmetic Rainbow Ramsey Multiplicities* (`arXiv:2601.05442v1`,
`arXiv_rainbow_ramsey.tex:301-304, 477-556`):

* `modFiveColoringNat` and `modFiveColoringZMod`: the 3-coloring $f = g \circ \iota$ of
  $\mathbb{Z}_n$ based on residue modulo $5$ (`0` $\mapsto$ red, `1, 4` $\mapsto$ blue,
  `2, 3` $\mapsto$ green; `arXiv_rainbow_ramsey.tex:502-510`).
* `card_monochromaticSolutionsZMod_schurEq_of_dvd`,
  `monoPropZModOf_schurEq_modFiveColoringZMod_of_dvd`, and
  `minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd`: when $5 \mid n$, only red pairs yield
  monochromatic Schur solutions, giving $(n / 5)^2 = n^2 / 25$ monochromatic solutions and
  proportion $1 / 25$ (`arXiv_rainbow_ramsey.tex:495, 513-521`).
* `card_monochromaticSolutionsZMod_schurEq_of_not_dvd_bounds`,
  `monoPropZModOf_schurEq_modFiveColoringZMod_le_of_not_dvd`, and
  `minMonoPropZMod_schurEq_le_of_not_dvd`: when $5 \nmid n$, combining the red lower triangle
  ($x + y < n$) and the four active blue/green upper triangles ($x + y \ge n$) yields
  $n^2 / 10 + O(n)$ monochromatic solutions and proportion $1 / 10 + o(1)$
  (`arXiv_rainbow_ramsey.tex:496, 523-555`).
* `thm_alexis`, `limsup_minMonoPropZMod_schurEq_le_one_tenth`, and
  `isThreeUncommonZMod_schurEq`: the Schur equation $x + y = z$ is $3$-uncommon over
  $\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:302-304, 488-499`).

## Main declarations

* `Papers.arxiv_2601_05442.modFiveColoringNat`
* `Papers.arxiv_2601_05442.modFiveColoringZMod`
* `Papers.arxiv_2601_05442.isRColoring_modFiveColoringZMod`
* `Papers.arxiv_2601_05442.card_monochromaticSolutionsZMod_schurEq_of_dvd`
* `Papers.arxiv_2601_05442.monoPropZModOf_schurEq_modFiveColoringZMod_of_dvd`
* `Papers.arxiv_2601_05442.minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd`
* `Papers.arxiv_2601_05442.card_monochromaticSolutionsZMod_schurEq_of_not_dvd_bounds`
* `Papers.arxiv_2601_05442.monoPropZModOf_schurEq_modFiveColoringZMod_le_of_not_dvd`
* `Papers.arxiv_2601_05442.minMonoPropZMod_schurEq_le_of_not_dvd`
* `Papers.arxiv_2601_05442.thm_alexis`
* `Papers.arxiv_2601_05442.limsup_minMonoPropZMod_schurEq_le_one_tenth`
* `Papers.arxiv_2601_05442.isThreeUncommonZMod_schurEq`
-/

public section

namespace Papers.arxiv_2601_05442

open Finset Filter Asymptotics

/-! ### The Modulo-5 3-Coloring (`arXiv_rainbow_ramsey.tex:502-510`) -/

/-- The modulo-5 3-coloring $g : \mathbb{N} \to \mathrm{Fin}\, 3$ assigning color $0$ (red) when
$x \equiv 0 \pmod 5$, color $1$ (blue) when $x \equiv \pm 1 \pmod 5$, and color $2$ (green) when
$x \equiv \pm 2 \pmod 5$ (`arXiv_rainbow_ramsey.tex:503-510`). -/
def modFiveColoringNat (x : ℕ) : Fin 3 :=
  if x % 5 = 0 then 0
  else if x % 5 = 1 ∨ x % 5 = 4 then 1
  else 2

theorem modFiveColoringNat_def (x : ℕ) :
    modFiveColoringNat x =
      if x % 5 = 0 then 0
      else if x % 5 = 1 ∨ x % 5 = 4 then 1
      else 2 := by rfl

@[simp]
theorem modFiveColoringNat_mod_five (x : ℕ) :
    modFiveColoringNat (x % 5) = modFiveColoringNat x := by
  simp [modFiveColoringNat]

/-- The modulo-5 3-coloring $f = g \circ \iota : \mathbb{Z}_n \to \mathrm{Fin}\, 3$
(`arXiv_rainbow_ramsey.tex:502-511`). -/
def modFiveColoringZMod {n : ℕ} (x : ZMod n) : Fin 3 :=
  modFiveColoringNat x.val

@[simp]
theorem modFiveColoringZMod_apply {n : ℕ} (x : ZMod n) :
    modFiveColoringZMod x = modFiveColoringNat x.val := by rfl

/-- For $n \ge 3$, `modFiveColoringZMod` is a surjective 3-coloring of $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:236, 502-511`). -/
theorem isRColoring_modFiveColoringZMod {n : ℕ} (hn : 3 ≤ n) :
    IsRColoring (modFiveColoringZMod (n := n)) := by
  rw [isRColoring_iff]
  intro ⟨c, hc⟩
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc3 with rfl | rfl | rfl
  · refine ⟨(0 : ZMod n), ?_⟩
    simp [modFiveColoringZMod, modFiveColoringNat]
  · refine ⟨(1 : ZMod n), ?_⟩
    have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
    simp [modFiveColoringZMod, modFiveColoringNat, h1]
  · refine ⟨(2 : ZMod n), ?_⟩
    have h2 : (2 : ZMod n).val = 2 := by
      change ((2 : ℕ) : ZMod n).val = 2
      exact ZMod.val_natCast_of_lt (by omega)
    simp [modFiveColoringZMod, modFiveColoringNat, h2]

/-! ### Reduction of Monochromatic Schur Triples to Pairs in $\{0, \dots, n - 1\}^2$ -/

/-- Bijection between monochromatic solutions to $x + y = z$ in $\mathbb{Z}_n$ and pairs
$(x, y) \in \{0, \dots, n - 1\}^2$ with $g(x) = g(y) = g((x + y) \bmod n)$
(`arXiv_rainbow_ramsey.tex:502-515`). -/
theorem card_monochromaticSolutionsZMod_schurEq_modFive (n : ℕ) [NeZero n] :
    (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card =
      ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ =>
        modFiveColoringNat p.1 = modFiveColoringNat p.2 ∧
          modFiveColoringNat p.2 = modFiveColoringNat ((p.1 + p.2) % n))).card := by
  refine Finset.card_bij (fun (t : ZMod n × ZMod n × ZMod n) _ => (t.1.val, t.2.1.val)) ?_ ?_ ?_
  · intro t ht
    rcases mem_monochromaticSolutionsZMod.mp ht with ⟨htsol, htm⟩
    have hteq : t.1 + t.2.1 = t.2.2 := by
      simpa [mem_solutionsZMod] using htsol
    have hzval : t.2.2.val = (t.1.val + t.2.1.val) % n := by
      rw [← hteq, ZMod.val_add]
    rcases (isMonochromaticTriple_iff _ _).mp htm with ⟨hm1, hm2⟩
    simp only [mem_filter, mem_product, mem_range]
    refine ⟨⟨ZMod.val_lt t.1, ZMod.val_lt t.2.1⟩, hm1, ?_⟩
    simpa [modFiveColoringZMod, hzval] using hm2
  · intro t₁ ht₁ t₂ ht₂ h
    rcases mem_monochromaticSolutionsZMod.mp ht₁ with ⟨htsol₁, _⟩
    rcases mem_monochromaticSolutionsZMod.mp ht₂ with ⟨htsol₂, _⟩
    have hteq₁ : t₁.1 + t₁.2.1 = t₁.2.2 := by simpa [mem_solutionsZMod] using htsol₁
    have hteq₂ : t₂.1 + t₂.2.1 = t₂.2.2 := by simpa [mem_solutionsZMod] using htsol₂
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨hx, hy⟩
    have hx' : t₁.1 = t₂.1 := ZMod.val_injective n hx
    have hy' : t₁.2.1 = t₂.2.1 := ZMod.val_injective n hy
    have hz' : t₁.2.2 = t₂.2.2 := by rw [← hteq₁, ← hteq₂, hx', hy']
    rcases t₁ with ⟨x₁, y₁, z₁⟩
    rcases t₂ with ⟨x₂, y₂, z₂⟩
    subst hx' hy' hz'
    rfl
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    rcases hp with ⟨⟨hx, hy⟩, hm1, hm2⟩
    refine ⟨((p.1 : ZMod n), (p.2 : ZMod n), ((p.1 + p.2 : ℕ) : ZMod n)), ?_, ?_⟩
    · rw [mem_monochromaticSolutionsZMod]
      refine ⟨?_, ?_⟩
      · simp [mem_solutionsZMod]
      · rw [isMonochromaticTriple_iff]
        simp only [modFiveColoringZMod_apply, ZMod.val_natCast_of_lt hx,
          ZMod.val_natCast_of_lt hy, ZMod.val_natCast]
        exact ⟨hm1, hm2⟩
    · simp [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

private theorem modFiveColoringNat_add_mono_iff (x y : ℕ) :
    (modFiveColoringNat x = modFiveColoringNat y ∧
      modFiveColoringNat y = modFiveColoringNat (x + y)) ↔
      x % 5 = 0 ∧ y % 5 = 0 := by
  have hsum : modFiveColoringNat (x + y) = modFiveColoringNat ((x % 5 + y % 5) % 5) := by
    rw [← Nat.add_mod, modFiveColoringNat_mod_five]
  rw [hsum]
  simp only [modFiveColoringNat, Fin.ext_iff]
  have hx : x % 5 < 5 := Nat.mod_lt x (by decide)
  have hy : y % 5 < 5 := Nat.mod_lt y (by decide)
  split_ifs <;> omega

/-! ### Case 1: $5 \mid n$ (`arXiv_rainbow_ramsey.tex:495, 513-521`) -/

private theorem card_range_mod_five_eq_zero (t : ℕ) :
    ((Finset.range (5 * t)).filter (fun x => x % 5 = 0)).card = t := by
  have heq : (Finset.range (5 * t)).filter (fun x => x % 5 = 0) =
      (Finset.range t).image (fun j => 5 * j) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      refine ⟨x / 5, ?_, by omega⟩
      omega
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [heq, card_image_of_injective, card_range]
  intro j₁ j₂ h
  dsimp only at h
  omega

/-- When $5 \mid n$, there are exactly $(n / 5)^2$ monochromatic solutions to $x + y = z$ over
$\mathbb{Z}_n$ under `modFiveColoringZMod`, all of which are red
(`arXiv_rainbow_ramsey.tex:513-519`, Equation (15)). -/
theorem card_monochromaticSolutionsZMod_schurEq_of_dvd (n : ℕ) [NeZero n] (h5 : 5 ∣ n) :
    (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card = (n / 5) ^ 2 := by
  rw [card_monochromaticSolutionsZMod_schurEq_modFive]
  have hfilter :
      (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ =>
        modFiveColoringNat p.1 = modFiveColoringNat p.2 ∧
          modFiveColoringNat p.2 = modFiveColoringNat ((p.1 + p.2) % n)) =
      ((Finset.range n).filter (fun x => x % 5 = 0)) ×ˢ
        ((Finset.range n).filter (fun y => y % 5 = 0)) := by
    ext p
    simp only [mem_filter, mem_product, mem_range]
    have hmod : ((p.1 + p.2) % n) % 5 = (p.1 + p.2) % 5 := Nat.mod_mod_of_dvd _ h5
    have hcol : modFiveColoringNat ((p.1 + p.2) % n) = modFiveColoringNat (p.1 + p.2) := by
      rw [← modFiveColoringNat_mod_five ((p.1 + p.2) % n), hmod, modFiveColoringNat_mod_five]
    rw [hcol, modFiveColoringNat_add_mono_iff]
    tauto
  rw [hfilter, card_product, ← sq]
  rcases h5 with ⟨t, rfl⟩
  rw [card_range_mod_five_eq_zero t, Nat.mul_div_right t (by decide)]

/-- When $5 \mid n$, the proportion of monochromatic solutions to $x + y = z$ over $\mathbb{Z}_n$
under `modFiveColoringZMod` is $1 / 25$ (`arXiv_rainbow_ramsey.tex:495, 517-521`). -/
theorem monoPropZModOf_schurEq_modFiveColoringZMod_of_dvd (n : ℕ) [NeZero n] (h5 : 5 ∣ n) :
    monoPropZModOf schurEq n modFiveColoringZMod = 1 / 25 := by
  rw [monoPropZModOf_def, card_monochromaticSolutionsZMod_schurEq_of_dvd n h5,
    card_solutionsZMod_schurEq]
  rcases h5 with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by
    intro h
    exact NeZero.ne (5 * t) (by simp [h])
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht0
  rw [Nat.mul_div_right t (by decide)]
  push_cast
  field_simp
  ring

/-- First branch of Equation (13) (`eq-schur-bounds`): when $5 \mid n$, the minimum monochromatic
proportion for $x + y = z$ over 3-colorings of $\mathbb{Z}_n$ is at most $1 / 25$
(`arXiv_rainbow_ramsey.tex:492-498`). -/
theorem minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd (n : ℕ) [NeZero n] (h5 : 5 ∣ n) :
    minMonoPropZMod schurEq 3 n ≤ 1 / 25 := by
  calc
    minMonoPropZMod schurEq 3 n ≤ monoPropZModOf schurEq n modFiveColoringZMod :=
      minMonoPropZMod_le_of schurEq modFiveColoringZMod
    _ = 1 / 25 := monoPropZModOf_schurEq_modFiveColoringZMod_of_dvd n h5

/-! ### Case 2: $5 \nmid n$ (`arXiv_rainbow_ramsey.tex:496, 523-556`) -/

private def tri (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + p.2 < m)

private theorem card_filter_product {α β : Type*}
    (s : Finset α) (t : Finset β) (P : α × β → Prop) [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter (fun y => P (x, y))).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, card_eq_sum_ones]

private theorem two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : ∑ i ∈ Finset.range m, (m + 1 - i) =
        (∑ i ∈ Finset.range m, (m - i)) + m := by
      calc
        ∑ i ∈ Finset.range m, (m + 1 - i) = ∑ i ∈ Finset.range m, ((m - i) + 1) := by
          refine sum_congr rfl fun i hi => ?_
          have : i < m := mem_range.mp hi
          omega
        _ = (∑ i ∈ Finset.range m, (m - i)) + m := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    rw [hstep, Nat.add_sub_cancel_left]
    calc
      2 * ((∑ i ∈ Finset.range m, (m - i)) + m + 1) =
          2 * (∑ i ∈ Finset.range m, (m - i)) + 2 * m + 2 := by ring
      _ = m * (m + 1) + 2 * m + 2 := by rw [ih]
      _ = (m + 1) * (m + 1 + 1) := by ring

private theorem two_mul_card_tri (m : ℕ) : 2 * (tri m).card = m * (m + 1) := by
  have hsum : (tri m).card = ∑ i ∈ Finset.range m, (m - i) := by
    rw [tri, card_filter_product]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < m := mem_range.mp hi
    have hfilt : (Finset.range m).filter (fun j => i + j < m) = Finset.range (m - i) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hfilt, card_range]
  rw [hsum, two_mul_sum_range_sub]

/-- The lower-triangle residue class
$\{(x, y) \in \{0, \dots, n - 1\}^2 : x + y < n,\; x \equiv a \pmod 5,\; y \equiv b \pmod 5\}$
(`arXiv_rainbow_ramsey.tex:523-529`). -/
def lowerTriangle (n a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 + p.2 < n ∧ p.1 % 5 = a ∧ p.2 % 5 = b)

/-- The upper-triangle residue class
$\{(x, y) \in \{0, \dots, n - 1\}^2 : x + y \ge n,\; x \equiv a \pmod 5,\; y \equiv b \pmod 5\}$
(`arXiv_rainbow_ramsey.tex:532-554`). -/
def upperTriangle (n a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter
    (fun p => n ≤ p.1 + p.2 ∧ p.1 % 5 = a ∧ p.2 % 5 = b)

private theorem card_lowerTriangle_le (n a b : ℕ) :
    (lowerTriangle n a b).card ≤ (tri (n / 5 + 2)).card := by
  refine Finset.card_le_card_of_injOn (fun p => (p.1 / 5, p.2 / 5)) ?_ ?_
  · intro p hp
    simp only [lowerTriangle, tri, mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp q hq h
    simp only [lowerTriangle, mem_coe, mem_filter, mem_product, mem_range] at hp hq
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨h1, h2⟩
    ext <;> omega

private theorem card_tri_le_card_lowerTriangle (n a b : ℕ) (ha : a < 5) (hb : b < 5) :
    (tri (n / 5 - 1)).card ≤ (lowerTriangle n a b).card := by
  refine Finset.card_le_card_of_injOn (fun p => (5 * p.1 + a, 5 * p.2 + b)) ?_ ?_
  · intro p hp
    simp only [lowerTriangle, tri, mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp q hq h
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨h1, h2⟩
    ext <;> omega

private theorem card_upperTriangle_le (n a b : ℕ) :
    (upperTriangle n a b).card ≤ (tri (n / 5 + 2)).card := by
  refine Finset.card_le_card_of_injOn (fun p => (n / 5 - p.1 / 5, n / 5 - p.2 / 5)) ?_ ?_
  · intro p hp
    simp only [upperTriangle, tri, mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp q hq h
    simp only [upperTriangle, mem_coe, mem_filter, mem_product, mem_range] at hp hq
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨h1, h2⟩
    ext <;> omega

private theorem card_tri_le_card_upperTriangle (n a b : ℕ) (ha : a < 5) (hb : b < 5) :
    (tri (n / 5 - 2)).card ≤ (upperTriangle n a b).card := by
  refine Finset.card_le_card_of_injOn
    (fun p => (5 * (n / 5 - 1 - p.1) + a, 5 * (n / 5 - 1 - p.2) + b)) ?_ ?_
  · intro p hp
    simp only [upperTriangle, tri, mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp q hq h
    simp only [tri, mem_coe, mem_filter, mem_product, mem_range] at hp hq
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨h1, h2⟩
    ext <;> omega

/-- The active upper-triangle residue pairs $(a, b) \in \{0, 1, 2, 3, 4\}^2$ yielding a
monochromatic solution when $x + y \ge n$ and $n \equiv r \pmod 5$
(`arXiv_rainbow_ramsey.tex:532-554`). -/
def activeUpperPairs (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 5 ×ˢ Finset.range 5).filter (fun p =>
    modFiveColoringNat p.1 = modFiveColoringNat p.2 ∧
      modFiveColoringNat p.2 = modFiveColoringNat ((p.1 + p.2 + 5 - r) % 5))

/-- For every non-zero remainder $r = n \bmod 5 \in \{1, 2, 3, 4\}$, there are exactly $4$ active
upper-triangle residue pairs (3 blue + 1 green when $r \in \{1, 4\}$, and 1 blue + 3 green when
$r \in \{2, 3\}$; `arXiv_rainbow_ramsey.tex:535-554`). -/
theorem card_activeUpperPairs (n : ℕ) (h5 : ¬ 5 ∣ n) :
    (activeUpperPairs (n % 5)).card = 4 := by
  have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> decide

private theorem upper_mod_five_eq (n x y : ℕ) (hx : x < n) (hy : y < n) (hxy : n ≤ x + y) :
    ((x + y) % n) % 5 = (x % 5 + y % 5 + 5 - n % 5) % 5 := by
  have hsub : (x + y) % n = x + y - n := by
    rw [Nat.mod_eq_sub_mod hxy]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  omega

/-- Exact decomposition of the monochromatic Schur solutions over $\mathbb{Z}_n$ into the red lower
triangle `lowerTriangle n 0 0` and the active upper triangles
(`arXiv_rainbow_ramsey.tex:523-554`). -/
theorem card_monochromaticSolutionsZMod_schurEq_eq_sum (n : ℕ) [NeZero n] :
    (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card =
      (lowerTriangle n 0 0).card +
        ∑ ab ∈ activeUpperPairs (n % 5), (upperTriangle n ab.1 ab.2).card := by
  rw [card_monochromaticSolutionsZMod_schurEq_modFive]
  have hunion :
      (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ =>
        modFiveColoringNat p.1 = modFiveColoringNat p.2 ∧
          modFiveColoringNat p.2 = modFiveColoringNat ((p.1 + p.2) % n)) =
      lowerTriangle n 0 0 ∪
        (activeUpperPairs (n % 5)).biUnion (fun ab => upperTriangle n ab.1 ab.2) := by
    ext p
    simp only [mem_filter, mem_product, mem_range, mem_union, mem_biUnion,
      lowerTriangle, upperTriangle, activeUpperPairs]
    constructor
    · rintro ⟨⟨hx, hy⟩, hm1, hm2⟩
      by_cases hlt : p.1 + p.2 < n
      · left
        have hmod : (p.1 + p.2) % n = p.1 + p.2 := Nat.mod_eq_of_lt hlt
        rw [hmod] at hm2
        exact ⟨⟨hx, hy⟩, hlt, (modFiveColoringNat_add_mono_iff p.1 p.2).mp ⟨hm1, hm2⟩⟩
      · right
        have hge : n ≤ p.1 + p.2 := Nat.le_of_not_lt hlt
        refine ⟨(p.1 % 5, p.2 % 5), ?_, ⟨⟨hx, hy⟩, hge, rfl, rfl⟩⟩
        refine ⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
        · simpa using hm1
        · rw [modFiveColoringNat_mod_five, hm2, ← modFiveColoringNat_mod_five ((p.1 + p.2) % n),
            upper_mod_five_eq n p.1 p.2 hx hy hge]
    · rintro (⟨⟨hx, hy⟩, hlt, ha, hb⟩ | ⟨ab, ⟨⟨_, _⟩, hm1, hm2⟩, ⟨⟨hx, hy⟩, hge, ha, hb⟩⟩)
      · have hmod : (p.1 + p.2) % n = p.1 + p.2 := Nat.mod_eq_of_lt hlt
        rw [hmod]
        exact ⟨⟨hx, hy⟩, (modFiveColoringNat_add_mono_iff p.1 p.2).mpr ⟨ha, hb⟩⟩
      · refine ⟨⟨hx, hy⟩, ?_, ?_⟩
        · rw [← modFiveColoringNat_mod_five p.1, ← modFiveColoringNat_mod_five p.2, ha, hb, hm1]
        · rw [← modFiveColoringNat_mod_five ((p.1 + p.2) % n),
            upper_mod_five_eq n p.1 p.2 hx hy hge, ha, hb, ← hm2, ← hb,
            modFiveColoringNat_mod_five]
  have hdisj1 :
      Disjoint (lowerTriangle n 0 0)
        ((activeUpperPairs (n % 5)).biUnion (fun ab => upperTriangle n ab.1 ab.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [lowerTriangle, upperTriangle, mem_biUnion, mem_filter] at hp1 hp2
    rcases hp2 with ⟨ab, _, _, hge, _, _⟩
    omega
  have hdisj2 :
      Set.PairwiseDisjoint (activeUpperPairs (n % 5) : Set (ℕ × ℕ))
        (fun ab => upperTriangle n ab.1 ab.2) := by
    intro ab₁ _ ab₂ _ hne
    change Disjoint (upperTriangle n ab₁.1 ab₁.2) (upperTriangle n ab₂.1 ab₂.2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [upperTriangle, mem_filter] at hp1 hp2
    apply hne
    ext
    · exact hp1.2.2.1.symm.trans hp2.2.2.1
    · exact hp1.2.2.2.symm.trans hp2.2.2.2
  rw [hunion, card_union_of_disjoint hdisj1, card_biUnion hdisj2]

/-- Explicit upper and lower bounds for the number of monochromatic solutions to $x + y = z$ over
$\mathbb{Z}_n$ under `modFiveColoringZMod` when $5 \nmid n$, showing
$|\mathrm{M}_{f, \mathbb{Z}_n}(x + y = z)| = n^2 / 10 + O(n)$
(`arXiv_rainbow_ramsey.tex:548-552`, Equation (18)). -/
theorem card_monochromaticSolutionsZMod_schurEq_of_not_dvd_bounds
    (n : ℕ) [NeZero n] (h5 : ¬ 5 ∣ n) :
    5 * ((n / 5 - 2) * (n / 5 - 1)) ≤
        2 * (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card ∧
      10 * (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card ≤
        n ^ 2 + 25 * n + 150 := by
  set k : ℕ := n / 5
  have hlow0 : (tri (k - 2)).card ≤ (lowerTriangle n 0 0).card :=
    le_trans (by
      refine card_le_card ?_
      intro p hp
      simp only [tri, mem_filter, mem_product, mem_range] at hp ⊢
      omega) (card_tri_le_card_lowerTriangle n 0 0 (by decide) (by decide))
  have hup0 : (lowerTriangle n 0 0).card ≤ (tri (k + 2)).card := card_lowerTriangle_le n 0 0
  have hlow_sum :
      4 * (tri (k - 2)).card ≤
        ∑ ab ∈ activeUpperPairs (n % 5), (upperTriangle n ab.1 ab.2).card := by
    calc
      4 * (tri (k - 2)).card =
          ∑ _ab ∈ activeUpperPairs (n % 5), (tri (k - 2)).card := by
        rw [sum_const, card_activeUpperPairs n h5, smul_eq_mul]
      _ ≤ ∑ ab ∈ activeUpperPairs (n % 5), (upperTriangle n ab.1 ab.2).card := by
        refine sum_le_sum fun ab hab => ?_
        simp only [activeUpperPairs, mem_filter, mem_product, mem_range] at hab
        exact card_tri_le_card_upperTriangle n ab.1 ab.2 hab.1.1 hab.1.2
  have hup_sum :
      (∑ ab ∈ activeUpperPairs (n % 5), (upperTriangle n ab.1 ab.2).card) ≤
        4 * (tri (k + 2)).card := by
    calc
      (∑ ab ∈ activeUpperPairs (n % 5), (upperTriangle n ab.1 ab.2).card) ≤
          ∑ _ab ∈ activeUpperPairs (n % 5), (tri (k + 2)).card :=
        sum_le_sum fun ab _ => card_upperTriangle_le n ab.1 ab.2
      _ = 4 * (tri (k + 2)).card := by
        rw [sum_const, card_activeUpperPairs n h5, smul_eq_mul]
  have hcard_eq := card_monochromaticSolutionsZMod_schurEq_eq_sum n
  have hlow_tri := two_mul_card_tri (k - 2)
  have hup_tri := two_mul_card_tri (k + 2)
  have h5k : 5 * k ≤ n := Nat.mul_div_le n 5
  constructor
  · have h1 : 5 * (tri (k - 2)).card ≤
        (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card := by
      omega
    have h2 : 5 * (2 * (tri (k - 2)).card) ≤
        2 * (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card := by
      omega
    rw [hlow_tri] at h2
    have h3 : (k - 2) * (k - 1) ≤ (k - 2) * (k - 2 + 1) := by
      apply Nat.mul_le_mul_left
      omega
    exact le_trans (Nat.mul_le_mul_left 5 h3) h2
  · have h1 : (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card ≤
        5 * (tri (k + 2)).card := by
      omega
    have h2 : 10 * (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card ≤
        25 * (2 * (tri (k + 2)).card) := by
      omega
    rw [hup_tri] at h2
    have h3 : 25 * ((k + 2) * (k + 2 + 1)) ≤ n ^ 2 + 25 * n + 150 := by
      nlinarith
    exact le_trans h2 h3

/-- When $5 \nmid n$, the monochromatic proportion under `modFiveColoringZMod` is at most
$1 / 10 + 35 / (2 n)$ (`arXiv_rainbow_ramsey.tex:496, 548-555`). -/
theorem monoPropZModOf_schurEq_modFiveColoringZMod_le_of_not_dvd
    (n : ℕ) [NeZero n] (h5 : ¬ 5 ∣ n) :
    monoPropZModOf schurEq n modFiveColoringZMod ≤ 1 / 10 + 35 / (2 * (n : ℝ)) := by
  rw [monoPropZModOf_def, card_solutionsZMod_schurEq]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h10 : 10 * (monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card ≤
      n ^ 2 + 175 * n := by
    have hbound := (card_monochromaticSolutionsZMod_schurEq_of_not_dvd_bounds n h5).2
    omega
  have h10_real :
      10 * ((monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card : ℝ) ≤
        (n : ℝ) ^ 2 + 175 * (n : ℝ) := by
    exact_mod_cast h10
  rw [div_le_iff₀ (by positivity)]
  calc
    ((monochromaticSolutionsZMod schurEq n modFiveColoringZMod).card : ℝ) ≤
        ((n : ℝ) ^ 2 + 175 * (n : ℝ)) / 10 := by linarith
    _ = (1 / 10 + 35 / (2 * (n : ℝ))) * ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      field_simp [ne_of_gt hn_real]
      ring

/-- Second branch of Equation (13) (`eq-schur-bounds`): when $5 \nmid n$, the minimum monochromatic
proportion for $x + y = z$ over 3-colorings of $\mathbb{Z}_n$ is at most
$1 / 10 + 35 / (2 n)$ (`arXiv_rainbow_ramsey.tex:492-498`). -/
theorem minMonoPropZMod_schurEq_le_of_not_dvd (n : ℕ) (h5 : ¬ 5 ∣ n) :
    minMonoPropZMod schurEq 3 n ≤ 1 / 10 + 35 / (2 * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by
    intro h
    exact h5 (h ▸ dvd_zero 5)
  have : NeZero n := ⟨hn0⟩
  exact le_trans (minMonoPropZMod_le_of schurEq modFiveColoringZMod)
    (monoPropZModOf_schurEq_modFiveColoringZMod_le_of_not_dvd n h5)

/-! ### Theorem 3.1 and Theorem 1.2 (`arXiv_rainbow_ramsey.tex:302-304, 488-499`) -/

/-- The error term $35 / (2 n)$ in the $5 \nmid n$ upper bound is $o(1)$ as $n \to \infty$
(`arXiv_rainbow_ramsey.tex:496`). -/
theorem isLittleO_schur_error :
    (fun n : ℕ => 35 / (2 * (n : ℝ))) =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (35 / (2 * c))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2c : (0 : ℝ) < 2 * c := by positivity
  have hnonneg : (0 : ℝ) ≤ 35 / (2 * (n : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hnonneg, norm_one, mul_one, div_le_iff₀ (by positivity)]
  have h1 : (35 : ℝ) < (N : ℝ) * (2 * c) := (div_lt_iff₀ h2c).mp hN
  nlinarith

/-- For all $n \ge 1$, the minimum monochromatic proportion for $x + y = z$ over 3-colorings of
$\mathbb{Z}_n$ satisfies $\mathrm{minMonoPropZMod} \le 1 / 10 + 35 / (2 n)$
(`arXiv_rainbow_ramsey.tex:492-498`). -/
theorem minMonoPropZMod_schurEq_le (n : ℕ) [NeZero n] :
    minMonoPropZMod schurEq 3 n ≤ 1 / 10 + 35 / (2 * (n : ℝ)) := by
  by_cases h5 : 5 ∣ n
  · have h1 : minMonoPropZMod schurEq 3 n ≤ 1 / 25 :=
      minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd n h5
    have h2 : (0 : ℝ) ≤ 35 / (2 * (n : ℝ)) := by positivity
    linarith
  · exact minMonoPropZMod_schurEq_le_of_not_dvd n h5

/-- The asymptotic upper limit of the minimum monochromatic proportion for $x + y = z$ over
3-colorings of $\mathbb{Z}_n$ is at most $1 / 10$ (`arXiv_rainbow_ramsey.tex:488-498`). -/
theorem limsup_minMonoPropZMod_schurEq_le_one_tenth :
    Filter.limsup (minMonoPropZMod schurEq 3) Filter.atTop ≤ 1 / 10 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_minMonoPropZMod_le_of_eventually_le
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (35 / (2 * ε))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have : NeZero n := ⟨by omega⟩
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2eps : (0 : ℝ) < 2 * ε := by positivity
  have herr : 35 / (2 * (n : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (35 : ℝ) < (N : ℝ) * (2 * ε) := (div_lt_iff₀ h2eps).mp hN
    nlinarith
  exact le_trans (minMonoPropZMod_schurEq_le n) (by linarith)

/-- The Schur equation $x + y = z$ is $3$-uncommon over $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:302-304, 488-489`, Theorem 1.2 and Theorem 3.1). -/
theorem isThreeUncommonZMod_schurEq : IsThreeUncommonZMod schurEq := by
  rw [isThreeUncommonZMod_def]
  exact lt_of_le_of_lt limsup_minMonoPropZMod_schurEq_le_one_tenth (by norm_num)

/-- Theorem 3.1 (`thm-alexis`, `eq-schur-bounds`): $x + y = z$ is $3$-uncommon over
$\mathbb{Z}_n$, with minimum monochromatic proportion at most $1 / 25$ when $5 \mid n$ and at most
$1 / 10 + o(1)$ when $5 \nmid n$ (`arXiv_rainbow_ramsey.tex:488-499`). -/
theorem thm_alexis :
    IsThreeUncommonZMod schurEq ∧
      (∀ n : ℕ, [NeZero n] → 5 ∣ n → minMonoPropZMod schurEq 3 n ≤ 1 / 25) ∧
      (∃ err : ℕ → ℝ, err =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
        ∀ n : ℕ, ¬ 5 ∣ n → minMonoPropZMod schurEq 3 n ≤ 1 / 10 + err n) :=
  ⟨isThreeUncommonZMod_schurEq,
    fun n _ h5 => minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd n h5,
    ⟨fun n : ℕ => 35 / (2 * (n : ℝ)), isLittleO_schur_error,
      minMonoPropZMod_schurEq_le_of_not_dvd⟩⟩

end Papers.arxiv_2601_05442
