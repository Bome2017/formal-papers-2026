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

public import Papers.arxiv_2601_05442.Defs
public import Papers.arxiv_2601_05442.IntervalAP
public import Papers.arxiv_2601_05442.ModularSolutions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Rainbow Ramsey Multiplicity of $x + y = 2z$ over $\mathbb{Z}_n$ (`arXiv:2601.05442`, Section 2)

This module formalizes the $\mathbb{Z}_n$ bounds and the main theorem (Theorem 1.1) from
Section 1 and Section 2 of *Bounds on Arithmetic Rainbow Ramsey Multiplicities*
(`arXiv:2601.05442v1`, `arXiv_rainbow_ramsey.tex:287-296, 399-475`):

* **3-AP parameterizations over $\mathbb{Z}_n$** (`apSolutionOfFirstLast`, `apSolutionOfDiff`,
  `arXiv_rainbow_ramsey.tex:279-285, 415, 462`).
* **Universal upper bound** (`rbZModOf_apEq_le_two_thirds`, `rbZMod_apEq_le_two_thirds`,
  `arXiv_rainbow_ramsey.tex:456-474`): for every 3-coloring of $\mathbb{Z}_n$, at least $1/3$ of
  the $n^2$ solutions to $x + y = 2z$ have $f(x) = f(z)$ and are non-rainbow, yielding
  $\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) \le 2 / 3$.
* **Modulo-3 coloring on $\mathbb{Z}_n$** (`modThreeColoringZMod`,
  `arXiv_rainbow_ramsey.tex:405-414`, Equation (8)).
* **Exact value when $3 \mid n$** (`result_Zn_is`, `arXiv_rainbow_ramsey.tex:293, 415-421, 473`):
  when $n = 3t$, a solution $(x, x + 2d, x + d)$ is rainbow under `modThreeColoringZMod` if and
  only if $d \not\equiv 0 \pmod 3$, giving $\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) = 2 / 3$.
* **Figure 1 triangle and lower bound when $3 \nmid n$**
  (`isRainbowTriple_apSolutionOfDiff_iff_of_le_half`,
  `card_rainbowSolutionsZMod_apEq_eq_two_mul_triangle_of_not_dvd`,
  `card_rainbowSolutionsZMod_apEq_eq_card_rainbowSolutionsIcc_of_not_dvd`, `result_Zn_not`,
  `arXiv_rainbow_ramsey.tex:292, 423-454`): when $3 \nmid n$, a 3-AP with
  $0 \le d \le \lfloor n/2 \rfloor$ is rainbow under `modThreeColoringZMod` iff $3 \nmid d$ and
  $x + 2d < n$ (Figure 1); doubling via the reversal involution yields $n^2 / 3 - O(n)$ rainbow
  solutions and $1/3 - o(1) \le \mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) \le 2/3$.
* **Theorem 1.1** (`isThreeRainbowUncommonZMod_apEq`, `thm_main`,
  `arXiv_rainbow_ramsey.tex:287-296`): $x + y = 2z$ is $3$-rainbow-uncommon over both $[n]$ and
  $\mathbb{Z}_n$.
-/

public section

namespace Papers.arxiv_2601_05442

open Finset Filter Asymptotics

/-! ### 3-AP Parameterizations over $\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:279-285, 415, 462`) -/

/-- The solution $(x, 2z - x, z)$ to $x + y = 2z$ in $\mathbb{Z}_n$ determined by its first term
$x$ and midpoint $z$ (`arXiv_rainbow_ramsey.tex:462`). -/
def apSolutionOfFirstLast {n : ℕ} (x z : ZMod n) : ZMod n × ZMod n × ZMod n := (x, 2 * z - x, z)

theorem apSolutionOfFirstLast_def {n : ℕ} (x z : ZMod n) :
    apSolutionOfFirstLast x z = (x, 2 * z - x, z) := by rfl

@[simp] theorem apSolutionOfFirstLast_fst {n : ℕ} (x z : ZMod n) :
    (apSolutionOfFirstLast x z).1 = x := by rfl
@[simp] theorem apSolutionOfFirstLast_snd_fst {n : ℕ} (x z : ZMod n) :
    (apSolutionOfFirstLast x z).2.1 = 2 * z - x := by rfl
@[simp] theorem apSolutionOfFirstLast_snd_snd {n : ℕ} (x z : ZMod n) :
    (apSolutionOfFirstLast x z).2.2 = z := by rfl

theorem apSolutionOfFirstLast_mem_solutionsZMod {n : ℕ} [NeZero n] (x z : ZMod n) :
    apSolutionOfFirstLast x z ∈ solutionsZMod apEq n := by
  rw [mem_solutionsZMod]
  simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat, one_mul,
    apSolutionOfFirstLast_fst, apSolutionOfFirstLast_snd_fst, apSolutionOfFirstLast_snd_snd]; ring

theorem eq_apSolutionOfFirstLast_of_mem_solutionsZMod {n : ℕ} [NeZero n]
    {t : ZMod n × ZMod n × ZMod n} (ht : t ∈ solutionsZMod apEq n) :
    t = apSolutionOfFirstLast t.1 t.2.2 := by
  have heq := mem_solutionsZMod.mp ht
  simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat, one_mul] at heq
  rw [apSolutionOfFirstLast_def]; refine Prod.ext rfl (Prod.ext ?_ rfl)
  calc t.2.1 = (t.1 + t.2.1) - t.1 := by ring
    _ = 2 * t.2.2 - t.1 := by rw [heq]

/-- The solution $(x, x + 2d, x + d)$ to $x + y = 2z$ in $\mathbb{Z}_n$ corresponding to the 3-AP
with initial term $x$ and common difference $d$ (`arXiv_rainbow_ramsey.tex:281, 415`). -/
def apSolutionOfDiff {n : ℕ} (x d : ZMod n) : ZMod n × ZMod n × ZMod n := (x, x + 2 * d, x + d)

theorem apSolutionOfDiff_def {n : ℕ} (x d : ZMod n) :
    apSolutionOfDiff x d = (x, x + 2 * d, x + d) := by rfl

@[simp] theorem apSolutionOfDiff_fst {n : ℕ} (x d : ZMod n) :
    (apSolutionOfDiff x d).1 = x := by rfl
@[simp] theorem apSolutionOfDiff_snd_fst {n : ℕ} (x d : ZMod n) :
    (apSolutionOfDiff x d).2.1 = x + 2 * d := by rfl
@[simp] theorem apSolutionOfDiff_snd_snd {n : ℕ} (x d : ZMod n) :
    (apSolutionOfDiff x d).2.2 = x + d := by rfl

theorem apSolutionOfDiff_mem_solutionsZMod {n : ℕ} [NeZero n] (x d : ZMod n) :
    apSolutionOfDiff x d ∈ solutionsZMod apEq n := by
  rw [mem_solutionsZMod]
  simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat, one_mul,
    apSolutionOfDiff_fst, apSolutionOfDiff_snd_fst, apSolutionOfDiff_snd_snd]; ring

theorem eq_apSolutionOfDiff_of_mem_solutionsZMod {n : ℕ} [NeZero n]
    {t : ZMod n × ZMod n × ZMod n} (ht : t ∈ solutionsZMod apEq n) :
    t = apSolutionOfDiff t.1 (t.2.2 - t.1) := by
  have heq := mem_solutionsZMod.mp ht
  simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat, one_mul] at heq
  rw [apSolutionOfDiff_def]; refine Prod.ext rfl (Prod.ext ?_ (by ring))
  calc t.2.1 = (t.1 + t.2.1) - t.1 := by ring
    _ = 2 * t.2.2 - t.1 := by rw [heq]
    _ = t.1 + 2 * (t.2.2 - t.1) := by ring

/-- Bijection between rainbow solutions to $x + y = 2z$ in $\mathbb{Z}_n$ and pairs $(x, z)$ whose
associated solution $(x, 2z - x, z)$ is rainbow (`arXiv_rainbow_ramsey.tex:462-465`). -/
theorem card_rainbowSolutionsZMod_apEq_eq_card_filter_firstLast (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    (rainbowSolutionsZMod apEq n f).card =
      (Finset.univ.filter (fun p : ZMod n × ZMod n =>
        IsRainbowTriple f (apSolutionOfFirstLast p.1 p.2))).card := by
  refine card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
  · intro t ht; rcases mem_rainbowSolutionsZMod.mp ht with ⟨htsol, htrb⟩
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rwa [← eq_apSolutionOfFirstLast_of_mem_solutionsZMod htsol]
  · intro t₁ ht₁ t₂ ht₂ hpair; rw [Prod.mk.injEq] at hpair; rcases hpair with ⟨hx, hz⟩
    have h1 := eq_apSolutionOfFirstLast_of_mem_solutionsZMod (mem_rainbowSolutionsZMod.mp ht₁).1
    have h2 := eq_apSolutionOfFirstLast_of_mem_solutionsZMod (mem_rainbowSolutionsZMod.mp ht₂).1
    exact h1.trans ((congrArg₂ apSolutionOfFirstLast hx hz).trans h2.symm)
  · intro p hp; rw [mem_filter] at hp; refine ⟨apSolutionOfFirstLast p.1 p.2, ?_, rfl⟩
    exact mem_rainbowSolutionsZMod.mpr ⟨apSolutionOfFirstLast_mem_solutionsZMod p.1 p.2, hp.2⟩

/-- Bijection between rainbow solutions to $x + y = 2z$ in $\mathbb{Z}_n$ and pairs $(x, d)$ whose
3-AP solution $(x, x + 2d, x + d)$ is rainbow (`arXiv_rainbow_ramsey.tex:415, 423`). -/
theorem card_rainbowSolutionsZMod_apEq_eq_card_filter_diff (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    (rainbowSolutionsZMod apEq n f).card =
      (Finset.univ.filter (fun p : ZMod n × ZMod n =>
        IsRainbowTriple f (apSolutionOfDiff p.1 p.2))).card := by
  refine card_bij (fun t _ => (t.1, t.2.2 - t.1)) ?_ ?_ ?_
  · intro t ht; rcases mem_rainbowSolutionsZMod.mp ht with ⟨htsol, htrb⟩
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rwa [← eq_apSolutionOfDiff_of_mem_solutionsZMod htsol]
  · intro t₁ ht₁ t₂ ht₂ hpair; rw [Prod.mk.injEq] at hpair; rcases hpair with ⟨hx, hd⟩
    have h1 := eq_apSolutionOfDiff_of_mem_solutionsZMod (mem_rainbowSolutionsZMod.mp ht₁).1
    have h2 := eq_apSolutionOfDiff_of_mem_solutionsZMod (mem_rainbowSolutionsZMod.mp ht₂).1
    exact h1.trans ((congrArg₂ apSolutionOfDiff hx hd).trans h2.symm)
  · intro p hp; rw [mem_filter] at hp; refine ⟨apSolutionOfDiff p.1 p.2, ?_, by simp⟩
    exact mem_rainbowSolutionsZMod.mpr ⟨apSolutionOfDiff_mem_solutionsZMod p.1 p.2, hp.2⟩

/-! ### Universal Upper Bound $\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) \le 2 / 3$
(`arXiv_rainbow_ramsey.tex:456-474`) -/

/-- The size of the $i$-th color class $\{x \in \mathbb{Z}_n : f(x) = i\}$. -/
def colorClassCard {n r : ℕ} [NeZero n] (f : ZMod n → Fin r) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun x : ZMod n => f x = i)).card

theorem colorClassCard_def {n r : ℕ} [NeZero n] (f : ZMod n → Fin r) (i : Fin r) :
    colorClassCard f i = (Finset.univ.filter (fun x : ZMod n => f x = i)).card := by rfl

private theorem fin_three_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem sum_colorClassCard_fin_three {n : ℕ} [NeZero n] (f : ZMod n → Fin 3) :
    colorClassCard f 0 + colorClassCard f 1 + colorClassCard f 2 = n := by
  let S0 := Finset.univ.filter (fun x : ZMod n => f x = 0)
  let S1 := Finset.univ.filter (fun x : ZMod n => f x = 1)
  let S2 := Finset.univ.filter (fun x : ZMod n => f x = 2)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1; simp only [S0, S1, mem_filter] at hx0 hx1
    have : (0 : Fin 3) = 1 := hx0.2.symm.trans hx1.2; revert this; decide
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x hx01 hx2
    simp only [S0, S1, S2, mem_union, mem_filter] at hx01 hx2
    rcases hx01 with ⟨_, h0⟩ | ⟨_, h1⟩
    · have : (0 : Fin 3) = 2 := h0.symm.trans hx2.2; revert this; decide
    · have : (1 : Fin 3) = 2 := h1.symm.trans hx2.2; revert this; decide
  have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
    ext x; simp only [S0, S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases fin_three_cases (f x) with h0 | h1 | h2
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
  rw [colorClassCard_def, colorClassCard_def, colorClassCard_def]
  change S0.card + S1.card + S2.card = n
  rw [← card_union_of_disjoint hdisj01, ← card_union_of_disjoint hdisj01_2, hunion,
    card_univ, ZMod.card]

/-- The number of monochromatic pairs $(x, z) \in \mathbb{Z}_n^2$ with $f(x) = f(z)$ equals the sum
of squares of the three color class sizes (`arXiv_rainbow_ramsey.tex:466-469`). -/
theorem card_monochromaticPairs_eq_sum_sq {n : ℕ} [NeZero n] (f : ZMod n → Fin 3) :
    (Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 = f p.2)).card =
      colorClassCard f 0 ^ 2 + colorClassCard f 1 ^ 2 + colorClassCard f 2 ^ 2 := by
  let S0 := Finset.univ.filter (fun x : ZMod n => f x = 0)
  let S1 := Finset.univ.filter (fun x : ZMod n => f x = 1)
  let S2 := Finset.univ.filter (fun x : ZMod n => f x = 2)
  have hdisj01 : Disjoint (S0 ×ˢ S0) (S1 ×ˢ S1) := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    simp only [S0, S1, mem_product, mem_filter] at hp0 hp1
    have : (0 : Fin 3) = 1 := hp0.1.2.symm.trans hp1.1.2; revert this; decide
  have hdisj01_2 : Disjoint ((S0 ×ˢ S0) ∪ (S1 ×ˢ S1)) (S2 ×ˢ S2) := by
    rw [Finset.disjoint_left]; intro p hp01 hp2
    simp only [S0, S1, S2, mem_union, mem_product, mem_filter] at hp01 hp2
    rcases hp01 with ⟨⟨_, h0⟩, _⟩ | ⟨⟨_, h1⟩, _⟩
    · have : (0 : Fin 3) = 2 := h0.symm.trans hp2.1.2; revert this; decide
    · have : (1 : Fin 3) = 2 := h1.symm.trans hp2.1.2; revert this; decide
  have hunion :
      Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 = f p.2) =
        ((S0 ×ˢ S0) ∪ (S1 ×ˢ S1)) ∪ (S2 ×ˢ S2) := by
    ext p; simp only [S0, S1, S2, mem_union, mem_product, mem_filter, mem_univ, true_and]
    constructor
    · intro h; rcases fin_three_cases (f p.1) with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨h0, h.symm.trans h0⟩)
      · exact Or.inl (Or.inr ⟨h1, h.symm.trans h1⟩)
      · exact Or.inr ⟨h2, h.symm.trans h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact h1.trans h2.symm
  rw [hunion, card_union_of_disjoint hdisj01_2, card_union_of_disjoint hdisj01,
    card_product, card_product, card_product, colorClassCard_def, colorClassCard_def,
    colorClassCard_def]
  change S0.card * S0.card + S1.card * S1.card + S2.card * S2.card =
    S0.card ^ 2 + S1.card ^ 2 + S2.card ^ 2; ring

/-- At least $n^2 / 3$ pairs $(x, z) \in \mathbb{Z}_n^2$ are monochromatic under any 3-coloring $f$
(`arXiv_rainbow_ramsey.tex:471`). -/
theorem sq_le_three_mul_card_monochromaticPairs {n : ℕ} [NeZero n] (f : ZMod n → Fin 3) :
    n ^ 2 ≤ 3 * (Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 = f p.2)).card := by
  have hsum : (colorClassCard f 0 : ℤ) + (colorClassCard f 1 : ℤ) + (colorClassCard f 2 : ℤ) =
      (n : ℤ) := by exact_mod_cast sum_colorClassCard_fin_three f
  rw [card_monochromaticPairs_eq_sum_sq f, ← Int.ofNat_le]; push_cast
  nlinarith [sq_nonneg ((colorClassCard f 0 : ℤ) - (colorClassCard f 1 : ℤ)),
    sq_nonneg ((colorClassCard f 1 : ℤ) - (colorClassCard f 2 : ℤ)),
    sq_nonneg ((colorClassCard f 2 : ℤ) - (colorClassCard f 0 : ℤ))]

/-- For any 3-coloring $f : \mathbb{Z}_n \to \mathrm{Fin}\, 3$, at most $2 n^2 / 3$ solutions to
$x + y = 2z$ are rainbow (`arXiv_rainbow_ramsey.tex:471-472`). -/
theorem three_mul_card_rainbowSolutionsZMod_apEq_le (n : ℕ) [NeZero n] (f : ZMod n → Fin 3) :
    3 * (rainbowSolutionsZMod apEq n f).card ≤ 2 * n ^ 2 := by
  rw [card_rainbowSolutionsZMod_apEq_eq_card_filter_firstLast]
  have hsub :
      Finset.univ.filter (fun p : ZMod n × ZMod n =>
        IsRainbowTriple f (apSolutionOfFirstLast p.1 p.2)) ⊆
      Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 ≠ f p.2) := by
    intro p hp; rw [mem_filter] at hp ⊢
    rcases (isRainbowTriple_iff _ _).mp hp.2 with ⟨_, h13, _⟩
    simp only [apSolutionOfFirstLast_fst, apSolutionOfFirstLast_snd_snd] at h13
    exact ⟨hp.1, h13⟩
  have hle := card_le_card hsub
  have hpart :
      (Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 = f p.2)).card +
        (Finset.univ.filter (fun p : ZMod n × ZMod n => f p.1 ≠ f p.2)).card = n ^ 2 := by
    have h := card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod n × ZMod n))) (p := fun p => f p.1 = f p.2)
    simpa [ZMod.card, sq] using h
  have hmono := sq_le_three_mul_card_monochromaticPairs f; omega

/-- For every 3-coloring $f$ of $\mathbb{Z}_n$, $\mathrm{rb}_{f, \mathbb{Z}_n}(x + y = 2z) \le 2/3$
(`arXiv_rainbow_ramsey.tex:459-473`). -/
theorem rbZModOf_apEq_le_two_thirds (n : ℕ) [NeZero n] (f : ZMod n → Fin 3) :
    rbZModOf apEq n f ≤ 2 / 3 := by
  rw [rbZModOf_def, card_solutionsZMod_apEq]
  have hn : 0 < (n : ℝ) ^ 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    positivity
  rw [Nat.cast_pow, div_le_iff₀ hn]
  have hle : (3 : ℝ) * ((rainbowSolutionsZMod apEq n f).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast three_mul_card_rainbowSolutionsZMod_apEq_le n f
  linarith

/-- Universal upper bound $\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) \le 2 / 3$
(`arXiv_rainbow_ramsey.tex:292-293, 456-474`). -/
theorem rbZMod_apEq_le_two_thirds (n : ℕ) : rbZMod apEq 3 n ≤ 2 / 3 := by
  by_cases hn : n = 0
  · subst hn; rw [rbZMod_zero]; norm_num
  · have : NeZero n := ⟨hn⟩
    rw [rbZMod_le_iff apEq (by decide)]; exact rbZModOf_apEq_le_two_thirds n

/-! ### The Modulo-3 Coloring on $\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:405-414`) -/

/-- The 3-coloring $f(\overline{x}) = (g \circ \iota)(\overline{x})$ of $\mathbb{Z}_n$ sending
$\iota(\overline{x}) \equiv 0 \pmod 3$ to $0$ (red = 1),
$\iota(\overline{x}) \equiv 1 \pmod 3$ to $1$ (blue = 2), and
$\iota(\overline{x}) \equiv 2 \pmod 3$ to $2$ (green = 3)
(`arXiv_rainbow_ramsey.tex:405-415`, Equation (8)). -/
def modThreeColoringZMod {n : ℕ} (x : ZMod n) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

theorem modThreeColoringZMod_def {n : ℕ} (x : ZMod n) :
    modThreeColoringZMod x = ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp] theorem modThreeColoringZMod_val {n : ℕ} (x : ZMod n) :
    (modThreeColoringZMod x).1 = x.val % 3 := by rfl

/-- For $n \ge 3$, `modThreeColoringZMod` is a surjective 3-coloring of $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:405-415`). -/
theorem isRColoring_modThreeColoringZMod {n : ℕ} (hn : 3 ≤ n) :
    IsRColoring (modThreeColoringZMod (n := n)) := by
  rw [isRColoring_iff]; intro ⟨c, hc⟩
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc3 with rfl | rfl | rfl
  · refine ⟨(0 : ZMod n), ?_⟩; ext; simp
  · refine ⟨(1 : ZMod n), ?_⟩; have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
    ext; simp [h1]
  · refine ⟨(2 : ZMod n), ?_⟩
    have h2 : (2 : ZMod n).val = 2 := ZMod.val_natCast_of_lt (n := n) (a := 2) (by omega)
    ext; simp [h2]

/-! ### Exact Rainbow Multiplicity when $3 \mid n$ (`result-Zn-is`,
`arXiv_rainbow_ramsey.tex:293, 415-421, 473`) -/

private theorem val_add_mod_three_of_dvd {n : ℕ} [NeZero n] (h3 : 3 ∣ n) (x y : ZMod n) :
    (x + y).val % 3 = (x.val + y.val) % 3 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h3]

private theorem val_add_two_mul_mod_three_of_dvd {n : ℕ} [NeZero n] (h3 : 3 ∣ n) (x d : ZMod n) :
    (x + 2 * d).val % 3 = (x.val + 2 * d.val) % 3 := by
  have hcast : x + 2 * d = ((x.val + 2 * d.val : ℕ) : ZMod n) := by push_cast; simp
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3]

/-- When $3 \mid n$, a 3-AP solution $(x, x + 2d, x + d)$ is rainbow under `modThreeColoringZMod`
if and only if $d \not\equiv 0 \pmod 3$ (`arXiv_rainbow_ramsey.tex:417-420`). -/
theorem isRainbowTriple_apSolutionOfDiff_of_dvd {n : ℕ} [NeZero n] (h3 : 3 ∣ n) (x d : ZMod n) :
    IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff x d) ↔ d.val % 3 ≠ 0 := by
  simp only [isRainbowTriple_iff, ne_eq, Fin.ext_iff, apSolutionOfDiff_fst,
    apSolutionOfDiff_snd_fst, apSolutionOfDiff_snd_snd, modThreeColoringZMod_val,
    val_add_two_mul_mod_three_of_dvd h3, val_add_mod_three_of_dvd h3]
  omega

private theorem card_filter_val_mod_three_ne_zero {n : ℕ} [NeZero n] (h3 : 3 ∣ n) :
    (Finset.univ.filter (fun d : ZMod n => d.val % 3 ≠ 0)).card = 2 * (n / 3) := by
  rcases h3 with ⟨t, rfl⟩
  have hbij :
      (Finset.univ.filter (fun d : ZMod (3 * t) => d.val % 3 ≠ 0)).card =
        ((Finset.range (3 * t)).filter (fun k : ℕ => k % 3 ≠ 0)).card := by
    refine card_bij (fun (d : ZMod (3 * t)) _ => d.val) ?_ ?_ ?_
    · intro d hd; rw [mem_filter] at hd ⊢; exact ⟨mem_range.mpr (ZMod.val_lt d), hd.2⟩
    · intro d₁ _ d₂ _ h; exact ZMod.val_injective (3 * t) h
    · intro k hk; rw [mem_filter, mem_range] at hk
      refine ⟨(k : ZMod (3 * t)), ?_, ZMod.val_natCast_of_lt hk.1⟩
      rw [mem_filter, ZMod.val_natCast_of_lt hk.1]; exact ⟨mem_univ _, hk.2⟩
  rw [hbij]
  have hpart :
      ((Finset.range (3 * t)).filter (fun k : ℕ => k % 3 = 0)).card +
        ((Finset.range (3 * t)).filter (fun k : ℕ => k % 3 ≠ 0)).card = 3 * t := by
    simpa using
      card_filter_add_card_filter_not (s := Finset.range (3 * t)) (p := fun k => k % 3 = 0)
  have hzero : ((Finset.range (3 * t)).filter (fun k : ℕ => k % 3 = 0)).card = t := by
    have himg :
        (Finset.range (3 * t)).filter (fun k : ℕ => k % 3 = 0) =
          (Finset.range t).image (fun j => 3 * j) := by
      ext k; simp only [mem_filter, mem_range, mem_image]
      refine ⟨fun ⟨_, _⟩ => ⟨k / 3, by omega, by omega⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, card_image_of_injective, card_range]
    exact fun j₁ j₂ h => Nat.eq_of_mul_eq_mul_left (by decide) h
  omega

/-- When $3 \mid n$, exactly $2 n^2 / 3$ solutions to $x + y = 2z$ in $\mathbb{Z}_n$ are rainbow
under `modThreeColoringZMod` (`arXiv_rainbow_ramsey.tex:421`). -/
theorem three_mul_card_rainbowSolutionsZMod_apEq_of_dvd (n : ℕ) [NeZero n] (h3 : 3 ∣ n) :
    3 * (rainbowSolutionsZMod apEq n modThreeColoringZMod).card = 2 * n ^ 2 := by
  rw [card_rainbowSolutionsZMod_apEq_eq_card_filter_diff]
  have hfilt :
      Finset.univ.filter (fun p : ZMod n × ZMod n =>
        IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff p.1 p.2)) =
      (Finset.univ : Finset (ZMod n)) ×ˢ
        Finset.univ.filter (fun d : ZMod n => d.val % 3 ≠ 0) := by
    ext ⟨x, d⟩
    rw [mem_filter, mem_product, mem_filter, isRainbowTriple_apSolutionOfDiff_of_dvd h3]
    simp
  rw [hfilt, card_product, card_univ, ZMod.card, card_filter_val_mod_three_ne_zero h3]
  rcases h3 with ⟨t, rfl⟩; rw [Nat.mul_div_right t (by decide)]; ring

theorem rbZModOf_apEq_modThreeColoringZMod_of_dvd (n : ℕ) [NeZero n] (h3 : 3 ∣ n) :
    rbZModOf apEq n modThreeColoringZMod = 2 / 3 := by
  rw [rbZModOf_def, card_solutionsZMod_apEq, Nat.cast_pow]
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hcard :
      (3 : ℝ) * ((rainbowSolutionsZMod apEq n modThreeColoringZMod).card : ℝ) =
        2 * (n : ℝ) ^ 2 := by
    exact_mod_cast three_mul_card_rainbowSolutionsZMod_apEq_of_dvd n h3
  rw [div_eq_iff hn0]; linarith

/-- **Equation (3)** (`result-Zn-is`, `arXiv_rainbow_ramsey.tex:293, 415-421, 473`):
when $3 \mid n$ ($n = 3t$ with $t \ge 1$), $\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) = 2 / 3$. -/
theorem result_Zn_is (n : ℕ) [NeZero n] (h3 : 3 ∣ n) :
    rbZMod apEq 3 n = 2 / 3 := by
  apply le_antisymm (rbZMod_apEq_le_two_thirds n)
  rw [← rbZModOf_apEq_modThreeColoringZMod_of_dvd n h3]
  exact rbZModOf_le_rbZMod apEq modThreeColoringZMod

/-! ### Figure 1 (`fig:graph`) Triangle and Lower Bound when $3 \nmid n$ (`result-Zn-not`,
`arXiv_rainbow_ramsey.tex:292, 423-454`) -/

private theorem mod_eq_sub_of_ge_of_lt_two_mul {m n : ℕ} (h1 : n ≤ m) (h2 : m < 2 * n) :
    m % n = m - n := by
  have hlt : m - n < n := by omega
  have heq : m = (m - n) + n := by omega
  conv_lhs => rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hlt

private theorem val_add_two_mul_eq_mod {n : ℕ} [NeZero n] (x d : ZMod n) :
    (x + 2 * d).val = (x.val + 2 * d.val) % n := by
  have hcast : x + 2 * d = ((x.val + 2 * d.val : ℕ) : ZMod n) := by push_cast; simp
  rw [hcast, ZMod.val_natCast]

private theorem add_mod_three_eq_zero_of_pairwise_ne {a b c : ℕ}
    (h : a % 3 ≠ b % 3 ∧ a % 3 ≠ c % 3 ∧ b % 3 ≠ c % 3) : (a + b + c) % 3 = 0 := by
  have hsum : a % 3 + b % 3 + c % 3 = 3 := by omega
  omega

/-- In the Figure 1 non-wrap-around region $x + 2d < n$, $(x, x + 2d, x + d)$ is rainbow under
`modThreeColoringZMod` if and only if $d \not\equiv 0 \pmod 3$
(`arXiv_rainbow_ramsey.tex:423-448`). -/
theorem isRainbowTriple_apSolutionOfDiff_of_add_two_mul_lt {n : ℕ} [NeZero n]
    {x d : ZMod n} (h : x.val + 2 * d.val < n) :
    IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff x d) ↔ d.val % 3 ≠ 0 := by
  have hd : (x + d).val = x.val + d.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
  have h2d : (x + 2 * d).val = x.val + 2 * d.val := by
    rw [val_add_two_mul_eq_mod, Nat.mod_eq_of_lt h]
  simp only [isRainbowTriple_iff, ne_eq, Fin.ext_iff, apSolutionOfDiff_fst,
    apSolutionOfDiff_snd_fst, apSolutionOfDiff_snd_snd, modThreeColoringZMod_val, hd, h2d]
  omega

/-- Figure 1 characterization (`arXiv_rainbow_ramsey.tex:423`): when $3 \nmid n$ and
$0 \le d \le \lfloor n / 2 \rfloor$, the 3-AP $(x, x + 2d, x + d)$ is rainbow under
`modThreeColoringZMod` if and only if $d \not\equiv 0 \pmod 3$ and $x + 2d < n$. -/
theorem isRainbowTriple_apSolutionOfDiff_iff_of_le_half {n : ℕ} [NeZero n] (h3 : ¬ 3 ∣ n)
    {x d : ZMod n} (hd : d.val ≤ n / 2) :
    IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff x d) ↔
      d.val % 3 ≠ 0 ∧ x.val + 2 * d.val < n := by
  have hn3 : n % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h3
  by_cases hlt : x.val + 2 * d.val < n
  · rw [isRainbowTriple_apSolutionOfDiff_of_add_two_mul_lt hlt]; simp [hlt]
  · simp only [hlt, and_false, iff_false]
    have hxlt : x.val < n := ZMod.val_lt x
    have h2d_ub : x.val + 2 * d.val < 2 * n := by omega
    have h2d_add : (x + 2 * d).val + n = x.val + 2 * d.val := by
      have : (x + 2 * d).val = x.val + 2 * d.val - n := by
        rw [val_add_two_mul_eq_mod, mod_eq_sub_of_ge_of_lt_two_mul (by omega) h2d_ub]
      omega
    intro hrb
    simp only [isRainbowTriple_iff, ne_eq, Fin.ext_iff, apSolutionOfDiff_fst,
      apSolutionOfDiff_snd_fst, apSolutionOfDiff_snd_snd, modThreeColoringZMod_val] at hrb
    have hsum_mod := add_mod_three_eq_zero_of_pairwise_ne hrb
    by_cases hxd : x.val + d.val < n
    · have hd_val : (x + d).val = x.val + d.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt hxd]
      have hrel : x.val + (x + 2 * d).val + (x + d).val + n = 3 * (x + d).val := by omega
      omega
    · have hd_add : (x + d).val + n = x.val + d.val := by
        have : (x + d).val = x.val + d.val - n := by
          rw [ZMod.val_add, mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)]
        omega
      have hrel : x.val + (x + 2 * d).val + (x + d).val = 3 * (x + d).val + n := by omega
      omega

/-- Specialization of `isRainbowTriple_apSolutionOfDiff_iff_of_le_half` for $d \not\equiv 0 \pmod 3$
(`arXiv_rainbow_ramsey.tex:423`: "Note that such a 3-AP is rainbow if and only if its corresponding
pair satisfies $x + 2d < n$"). -/
theorem isRainbowTriple_apSolutionOfDiff_iff_lt_of_not_dvd {n : ℕ} [NeZero n] (h3 : ¬ 3 ∣ n)
    {x d : ZMod n} (hd : d.val ≤ n / 2) (hd3 : d.val % 3 ≠ 0) :
    IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff x d) ↔ x.val + 2 * d.val < n := by
  rw [isRainbowTriple_apSolutionOfDiff_iff_of_le_half h3 hd, and_iff_right hd3]

/-- The Figure 1 triangle of pairs $(x, d) \in \mathbb{Z}_n^2$ with
$0 < d \le \lfloor n / 2 \rfloor$, $3 \nmid d$, and $x + 2d < n$
(`arXiv_rainbow_ramsey.tex:423-449`, Figure 1). -/
def figOneTriangle (n : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) :=
  Finset.univ.filter (fun p : ZMod n × ZMod n =>
    0 < p.2.val ∧ p.2.val ≤ n / 2 ∧ p.2.val % 3 ≠ 0 ∧ p.1.val + 2 * p.2.val < n)

theorem figOneTriangle_def (n : ℕ) [NeZero n] :
    figOneTriangle n =
      Finset.univ.filter (fun p : ZMod n × ZMod n =>
        0 < p.2.val ∧ p.2.val ≤ n / 2 ∧ p.2.val % 3 ≠ 0 ∧ p.1.val + 2 * p.2.val < n) := by rfl

/-- When $3 \nmid n$, every rainbow solution $(x, y, z)$ in
$\mathrm{Rb}_{f, \mathbb{Z}_n}(x + y = 2z)$ under `modThreeColoringZMod` is non-wrap-around in
$\mathbb{N}$, i.e., satisfies $x + y = 2z$ in $\{0, \dots, n - 1\}$
(`arXiv_rainbow_ramsey.tex:423-453`). -/
theorem val_add_eq_two_mul_val_of_mem_rainbowSolutionsZMod_of_not_dvd {n : ℕ} [NeZero n]
    (h3 : ¬ 3 ∣ n) {t : ZMod n × ZMod n × ZMod n}
    (ht : t ∈ rainbowSolutionsZMod apEq n modThreeColoringZMod) :
    t.1.val + t.2.1.val = 2 * t.2.2.val := by
  rcases mem_rainbowSolutionsZMod.mp ht with ⟨htsol, htrb⟩
  let d : ZMod n := t.2.2 - t.1
  have ht_eq : t = apSolutionOfDiff t.1 d := eq_apSolutionOfDiff_of_mem_solutionsZMod htsol
  by_cases hd : d.val ≤ n / 2
  · have htrb' : IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff t.1 d) := ht_eq ▸ htrb
    rcases (isRainbowTriple_apSolutionOfDiff_iff_of_le_half h3 hd).mp htrb' with ⟨_, hlt⟩
    have hy : t.2.1.val = t.1.val + 2 * d.val := by
      have : t.2.1 = t.1 + 2 * d := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1) ht_eq
      rw [this, val_add_two_mul_eq_mod, Nat.mod_eq_of_lt hlt]
    have hz : t.2.2.val = t.1.val + d.val := by
      have : t.2.2 = t.1 + d := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.2) ht_eq
      rw [this, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hd_gt : n / 2 < d.val := Nat.lt_of_not_ge hd
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hd_gt; omega
    have hneg_val : (-d).val = n - d.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h0 => False.elim (hd_ne h0))]
    have hneg_le : (-d).val ≤ n / 2 := by have := ZMod.val_lt d; omega
    have hrev_eq : (t.2.1, t.1, t.2.2) = apSolutionOfDiff t.2.1 (-d) := by
      have hy : t.2.1 = t.1 + 2 * d := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1) ht_eq
      have hz : t.2.2 = t.1 + d := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.2) ht_eq
      rw [apSolutionOfDiff_def]
      refine Prod.ext rfl (Prod.ext (by rw [hy]; ring) (by rw [hy, hz]; ring))
    have hrev_rb : IsRainbowTriple modThreeColoringZMod (apSolutionOfDiff t.2.1 (-d)) := by
      rw [← hrev_eq, isRainbowTriple_iff]
      rcases (isRainbowTriple_iff _ _).mp htrb with ⟨h12, h13, h23⟩
      exact ⟨h12.symm, h23, h13⟩
    rcases (isRainbowTriple_apSolutionOfDiff_iff_of_le_half h3 hneg_le).mp hrev_rb with ⟨_, hlt⟩
    have hx : t.1.val = t.2.1.val + 2 * (-d).val := by
      have : t.1 = t.2.1 + 2 * (-d) := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1) hrev_eq
      rw [this, val_add_two_mul_eq_mod, Nat.mod_eq_of_lt hlt]
    have hz : t.2.2.val = t.2.1.val + (-d).val := by
      have : t.2.2 = t.2.1 + (-d) := by
        simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.2) hrev_eq
      rw [this, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem mem_figOneTriangle_of_val_lt {n : ℕ} [NeZero n] {x y z : ZMod n}
    (hval : x.val + y.val = 2 * z.val) (hlt : x.val < y.val)
    (hrb : IsRainbowTriple modThreeColoringZMod (x, y, z)) :
    (x, z - x) ∈ figOneTriangle n ∧ apSolutionOfDiff x (z - x) = (x, y, z) := by
  have hsol : (x, y, z) ∈ solutionsZMod apEq n := by
    rw [mem_solutionsZMod]; simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat,
      one_mul]
    have hcast := congrArg (Nat.cast (R := ZMod n)) hval; push_cast at hcast; simpa using hcast
  have hdiff : apSolutionOfDiff x (z - x) = (x, y, z) :=
    (eq_apSolutionOfDiff_of_mem_solutionsZMod hsol).symm
  have hd_cast : ((z.val - x.val : ℕ) : ZMod n) = z - x := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hd_val : (z - x).val = z.val - x.val := by
    rw [← hd_cast, ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)]
  have hlt_n : x.val + 2 * (z - x).val < n := by have := ZMod.val_lt y; omega
  have hd3 : (z - x).val % 3 ≠ 0 :=
    (isRainbowTriple_apSolutionOfDiff_of_add_two_mul_lt hlt_n).mp (hdiff.symm ▸ hrb)
  refine ⟨?_, hdiff⟩
  rw [figOneTriangle_def, mem_filter]; have hy_lt : y.val < n := ZMod.val_lt y; dsimp only
  exact ⟨mem_univ _, by omega, by omega, hd3, hlt_n⟩

/-- Doubling the Figure 1 triangle count (`arXiv_rainbow_ramsey.tex:423, 452-453`): when
$3 \nmid n$, the total number of rainbow solutions to $x + y = 2z$ in $\mathbb{Z}_n$ under
`modThreeColoringZMod` is twice the cardinality of `figOneTriangle n`. -/
theorem card_rainbowSolutionsZMod_apEq_eq_two_mul_triangle_of_not_dvd (n : ℕ) [NeZero n]
    (h3 : ¬ 3 ∣ n) :
    (rainbowSolutionsZMod apEq n modThreeColoringZMod).card = 2 * (figOneTriangle n).card := by
  let fwd := (figOneTriangle n).image (fun p => apSolutionOfDiff p.1 p.2)
  let rev := (figOneTriangle n).image (fun p => (p.1 + 2 * p.2, p.1, p.1 + p.2))
  have hfwd_card : fwd.card = (figOneTriangle n).card := by
    refine card_image_of_injOn fun p₁ _ p₂ _ h => ?_
    have hx : p₁.1 = p₂.1 := by simpa using congrArg (fun t : ZMod n × ZMod n × ZMod n => t.1) h
    have hxz : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by
      simpa using congrArg (fun t : ZMod n × ZMod n × ZMod n => t.2.2) h
    rw [hx] at hxz; exact Prod.ext hx (add_left_cancel hxz)
  have hrev_card : rev.card = (figOneTriangle n).card := by
    refine card_image_of_injOn fun p₁ _ p₂ _ h => ?_
    have hx : p₁.1 = p₂.1 := congrArg (fun t : ZMod n × ZMod n × ZMod n => t.2.1) h
    have hxz : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg (fun t : ZMod n × ZMod n × ZMod n => t.2.2) h
    rw [hx] at hxz; exact Prod.ext hx (add_left_cancel hxz)
  have hdisj : Disjoint fwd rev := by
    rw [Finset.disjoint_left]; intro t htf htr
    rcases mem_image.mp htf with ⟨p₁, hp₁, rfl⟩; rcases mem_image.mp htr with ⟨p₂, hp₂, heq⟩
    rw [figOneTriangle_def, mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨_, hd₁_pos, _, _, hlt₁⟩; rcases hp₂ with ⟨_, hd₂_pos, _, _, hlt₂⟩
    have hx1 : (p₁.1 + 2 * p₁.2).val = p₁.1.val + 2 * p₁.2.val := by
      rw [val_add_two_mul_eq_mod, Nat.mod_eq_of_lt hlt₁]
    have hx2 : (p₂.1 + 2 * p₂.2).val = p₂.1.val + 2 * p₂.2.val := by
      rw [val_add_two_mul_eq_mod, Nat.mod_eq_of_lt hlt₂]
    have heq1 : (p₂.1 + 2 * p₂.2).val = p₁.1.val := by
      simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.1.val) heq
    have heq2 : p₂.1.val = (p₁.1 + 2 * p₁.2).val := by
      simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1.val) heq
    omega
  have hunion : rainbowSolutionsZMod apEq n modThreeColoringZMod = fwd ∪ rev := by
    ext ⟨x, y, z⟩; simp only [mem_union, fwd, rev, mem_image]
    constructor
    · intro ht
      have hval := val_add_eq_two_mul_val_of_mem_rainbowSolutionsZMod_of_not_dvd h3 ht
      dsimp only at hval
      rcases mem_rainbowSolutionsZMod.mp ht with ⟨_, htrb⟩
      rcases (isRainbowTriple_iff _ _).mp htrb with ⟨h12, h13, h23⟩
      have hne : x.val ≠ y.val := fun h => h12 (by ext; simp [h])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases mem_figOneTriangle_of_val_lt hval hlt htrb with ⟨hmem, hdiff⟩
        exact Or.inl ⟨(x, z - x), hmem, hdiff⟩
      · have hval' : y.val + x.val = 2 * z.val := by omega
        have htrb' : IsRainbowTriple modThreeColoringZMod (y, x, z) :=
          (isRainbowTriple_iff _ _).mpr ⟨h12.symm, h23, h13⟩
        rcases mem_figOneTriangle_of_val_lt hval' hgt htrb' with ⟨hmem, hdiff⟩
        refine Or.inr ⟨(y, z - y), hmem, ?_⟩
        have hx_eq : y + 2 * (z - y) = x := by
          simpa using congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1) hdiff
        have hz_eq : y + (z - y) = z := by ring
        rw [hx_eq, hz_eq]
    · rintro (⟨p, hp, hfwd⟩ | ⟨p, hp, hrev⟩)
      · rw [← hfwd]; rw [figOneTriangle_def, mem_filter] at hp; rcases hp with ⟨_, _, _, hd3, hlt⟩
        exact mem_rainbowSolutionsZMod.mpr ⟨apSolutionOfDiff_mem_solutionsZMod p.1 p.2,
          (isRainbowTriple_apSolutionOfDiff_of_add_two_mul_lt hlt).mpr hd3⟩
      · rw [← hrev]; rw [figOneTriangle_def, mem_filter] at hp; rcases hp with ⟨_, _, _, hd3, hlt⟩
        have hrb := (isRainbowTriple_apSolutionOfDiff_of_add_two_mul_lt hlt).mpr hd3
        rcases (isRainbowTriple_iff _ _).mp hrb with ⟨h12, h13, h23⟩
        simp only [apSolutionOfDiff_fst, apSolutionOfDiff_snd_fst, apSolutionOfDiff_snd_snd]
          at h12 h13 h23
        refine mem_rainbowSolutionsZMod.mpr ⟨?_, (isRainbowTriple_iff _ _).mpr ⟨h12.symm, h23, h13⟩⟩
        rw [mem_solutionsZMod]
        simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat, one_mul]; ring
  rw [hunion, card_union_of_disjoint hdisj, hfwd_card, hrev_card, two_mul]

/-- For every $n \ge 1$, the shift map $(x, y, z) \mapsto (x - 1, y - 1, z - 1) \bmod n$ embeds
`rainbowSolutionsIcc apEq n modThreeColoringIcc` injectively into
`rainbowSolutionsZMod apEq n modThreeColoringZMod`. -/
theorem card_rainbowSolutionsIcc_le_card_rainbowSolutionsZMod_apEq (n : ℕ) [NeZero n] :
    (rainbowSolutionsIcc apEq n modThreeColoringIcc).card ≤
      (rainbowSolutionsZMod apEq n modThreeColoringZMod).card := by
  refine card_le_card_of_injOn
    (fun t : ℕ × ℕ × ℕ =>
      (((t.1 - 1 : ℕ) : ZMod n), ((t.2.1 - 1 : ℕ) : ZMod n), ((t.2.2 - 1 : ℕ) : ZMod n))) ?_ ?_
  · intro t ht
    rcases mem_rainbowSolutionsIcc.mp ht with ⟨htsol, htrb⟩
    rcases mem_solutionsIcc.mp htsol with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩, heq⟩
    simp only [apEq_a, apEq_b, apEq_c, one_mul] at heq
    have hsub_eq : (t.1 - 1) + (t.2.1 - 1) = 2 * (t.2.2 - 1) := by omega
    have hsol_zmod :
        (((t.1 - 1 : ℕ) : ZMod n), ((t.2.1 - 1 : ℕ) : ZMod n), ((t.2.2 - 1 : ℕ) : ZMod n)) ∈
          solutionsZMod apEq n := by
      rw [mem_solutionsZMod]; simp only [apEq_a, apEq_b, apEq_c, Nat.cast_one, Nat.cast_ofNat,
        one_mul]
      have hcast := congrArg (Nat.cast (R := ZMod n)) hsub_eq; push_cast at hcast; exact hcast
    have hx_val : (((t.1 - 1 : ℕ) : ZMod n)).val = t.1 - 1 := ZMod.val_natCast_of_lt (by omega)
    have hy_val : (((t.2.1 - 1 : ℕ) : ZMod n)).val = t.2.1 - 1 := ZMod.val_natCast_of_lt (by omega)
    have hz_val : (((t.2.2 - 1 : ℕ) : ZMod n)).val = t.2.2 - 1 := ZMod.val_natCast_of_lt (by omega)
    refine mem_rainbowSolutionsZMod.mpr ⟨hsol_zmod, ?_⟩
    simp only [isRainbowTriple_iff, ne_eq, Fin.ext_iff, modThreeColoringIcc_val,
      modThreeColoringZMod_val, hx_val, hy_val, hz_val] at htrb ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ h
    rcases mem_rainbowSolutionsIcc.mp ht₁ with ⟨htsol₁, _⟩
    rcases mem_rainbowSolutionsIcc.mp ht₂ with ⟨htsol₂, _⟩
    rcases mem_solutionsIcc.mp htsol₁ with ⟨⟨hx1₁, hx2₁⟩, ⟨hy1₁, hy2₁⟩, ⟨hz1₁, hz2₁⟩, _⟩
    rcases mem_solutionsIcc.mp htsol₂ with ⟨⟨hx1₂, hx2₂⟩, ⟨hy1₂, hy2₂⟩, ⟨hz1₂, hz2₂⟩, _⟩
    have hx : t₁.1 - 1 = t₂.1 - 1 := by
      have h1 := congrArg (fun s : ZMod n × ZMod n × ZMod n => s.1.val) h; dsimp at h1
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
    have hy : t₁.2.1 - 1 = t₂.2.1 - 1 := by
      have h2 := congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.1.val) h; dsimp at h2
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    have hz : t₁.2.2 - 1 = t₂.2.2 - 1 := by
      have h3 := congrArg (fun s : ZMod n × ZMod n × ZMod n => s.2.2.val) h; dsimp at h3
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h3
    refine Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- When $3 \nmid n$, the non-wrap-around shift bijection identifies
`rainbowSolutionsZMod apEq n modThreeColoringZMod` with
`rainbowSolutionsIcc apEq n modThreeColoringIcc`. -/
theorem card_rainbowSolutionsZMod_apEq_eq_card_rainbowSolutionsIcc_of_not_dvd (n : ℕ) [NeZero n]
    (h3 : ¬ 3 ∣ n) :
    (rainbowSolutionsZMod apEq n modThreeColoringZMod).card =
      (rainbowSolutionsIcc apEq n modThreeColoringIcc).card := by
  apply le_antisymm _ (card_rainbowSolutionsIcc_le_card_rainbowSolutionsZMod_apEq n)
  refine card_le_card_of_injOn
    (fun t : ZMod n × ZMod n × ZMod n => (t.1.val + 1, t.2.1.val + 1, t.2.2.val + 1)) ?_ ?_
  · intro t ht
    have hval := val_add_eq_two_mul_val_of_mem_rainbowSolutionsZMod_of_not_dvd h3 ht
    rcases mem_rainbowSolutionsZMod.mp ht with ⟨_, htrb⟩
    have hx := ZMod.val_lt t.1; have hy := ZMod.val_lt t.2.1; have hz := ZMod.val_lt t.2.2
    refine mem_rainbowSolutionsIcc.mpr ⟨?_, ?_⟩
    · rw [mem_solutionsIcc]; simp only [apEq_a, apEq_b, apEq_c, one_mul]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · simp only [isRainbowTriple_iff, ne_eq, Fin.ext_iff, modThreeColoringZMod_val,
        modThreeColoringIcc_val] at htrb ⊢; omega
  · intro t₁ _ t₂ _ h
    have hx : t₁.1.val = t₂.1.val := Nat.add_right_cancel (congrArg Prod.fst h)
    have hy : t₁.2.1.val = t₂.2.1.val := Nat.add_right_cancel (congrArg (fun s => s.2.1) h)
    have hz : t₁.2.2.val = t₂.2.2.val := Nat.add_right_cancel (congrArg (fun s => s.2.2) h)
    exact Prod.ext (ZMod.val_injective n hx)
      (Prod.ext (ZMod.val_injective n hy) (ZMod.val_injective n hz))

/-- Equation (9) (`arXiv_rainbow_ramsey.tex:450-452`): when $3 \nmid n$, twice the Figure 1 triangle
cardinality equals `|\mathrm{Rb}_{f, [n]}(x + y = 2z)| = n^2 / 3 + O(n)`. -/
theorem two_mul_card_figOneTriangle_eq_card_rainbowSolutionsIcc_of_not_dvd (n : ℕ) [NeZero n]
    (h3 : ¬ 3 ∣ n) :
    2 * (figOneTriangle n).card = (rainbowSolutionsIcc apEq n modThreeColoringIcc).card := by
  rw [← card_rainbowSolutionsZMod_apEq_eq_two_mul_triangle_of_not_dvd n h3,
    card_rainbowSolutionsZMod_apEq_eq_card_rainbowSolutionsIcc_of_not_dvd n h3]

/-- Lower bound $|\mathrm{Rb}_{f, [n]}(x + y = 2z)| / n^2 \le
\mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z)$. -/
theorem card_rainbowSolutionsIcc_div_sq_le_rbZMod_apEq (n : ℕ) [NeZero n] :
    ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) / (n : ℝ) ^ 2 ≤
      rbZMod apEq 3 n := by
  refine le_trans ?_ (rbZModOf_le_rbZMod apEq modThreeColoringZMod)
  rw [rbZModOf_def, card_solutionsZMod_apEq, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_rainbowSolutionsIcc_le_card_rainbowSolutionsZMod_apEq n))
    (sq_nonneg (n : ℝ))

private theorem tendsto_card_rainbowSolutionsIcc_div_sq :
    Tendsto (fun n : ℕ =>
      ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (1 / 3 : ℝ)) := by
  have ho :
      (fun n : ℕ => ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) -
        (n : ℝ) ^ 2 / 3) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    refine card_rainbowSolutionsIcc_apEq_isBigO.trans_isLittleO ?_
    rw [isLittleO_iff_tendsto']
    · refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sq, div_mul_eq_div_div, div_self hn0, one_div]; rfl
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact False.elim (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) h0)
  have h0 :
      Tendsto (fun n : ℕ =>
        (((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) - (n : ℝ) ^ 2 / 3) /
          (n : ℝ) ^ 2) atTop (nhds 0) := by
    refine (isLittleO_iff_tendsto' ?_).mp ho
    filter_upwards [eventually_ge_atTop 1] with n hn hsq0
    exact False.elim (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) hsq0)
  have hadd := h0.add (tendsto_const_nhds (x := (1 / 3 : ℝ)))
  rw [zero_add] at hadd; refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [sub_div, div_right_comm, div_self hn0, sub_add_cancel]

/-- **Equation (2)** (`result-Zn-not`, `arXiv_rainbow_ramsey.tex:292, 423-474`):
when $3 \nmid n$, $1 / 3 - o(1) \le \mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z) \le 2 / 3$. -/
theorem result_Zn_not :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ n : ℕ, ¬ (3 ∣ n) →
        (1 / 3 : ℝ) - err n ≤ rbZMod apEq 3 n ∧ rbZMod apEq 3 n ≤ 2 / 3 := by
  let err : ℕ → ℝ := fun n =>
    (1 / 3 : ℝ) - ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) / (n : ℝ) ^ 2
  have herr : err =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    simpa [err] using
      (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub tendsto_card_rainbowSolutionsIcc_div_sq
  refine ⟨err, herr, fun n h3 => ?_⟩
  have : NeZero n := ⟨fun h0 => h3 (h0 ▸ dvd_zero 3)⟩
  refine ⟨?_, rbZMod_apEq_le_two_thirds n⟩
  dsimp [err]; rw [sub_sub_cancel]; exact card_rainbowSolutionsIcc_div_sq_le_rbZMod_apEq n

/-- Asymptotic lower limit $1 / 3 \le \liminf_{n \to \infty} \mathrm{rb}_{\mathbb{Z}_n}(x + y = 2z)$
(`arXiv_rainbow_ramsey.tex:292-293`). -/
theorem one_third_le_liminf_rbZMod_apEq :
    (1 / 3 : ℝ) ≤ Filter.liminf (rbZMod apEq 3) atTop := by
  refine le_of_forall_lt fun c hc => ?_
  let c' : ℝ := (c + 1 / 3) / 2
  have hcc' : c < c' := by dsimp [c']; linarith
  have hc' : c' < 1 / 3 := by dsimp [c']; linarith
  have hev := tendsto_card_rainbowSolutionsIcc_div_sq.eventually (eventually_gt_nhds hc')
  have hev_le : ∀ᶠ n in atTop, c' ≤ rbZMod apEq 3 n := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have : NeZero n := ⟨by omega⟩
    exact le_trans (le_of_lt hn) (card_rainbowSolutionsIcc_div_sq_le_rbZMod_apEq n)
  exact lt_of_lt_of_le hcc' (le_liminf_rbZMod_of_eventually_le apEq hev_le)

/-- **Theorem 1.1 ($\mathbb{Z}_n$ part)** (`thm-main`, `arXiv_rainbow_ramsey.tex:287-295`):
the equation $x + y = 2z$ is $3$-rainbow-uncommon over $\mathbb{Z}_n$. -/
theorem isThreeRainbowUncommonZMod_apEq : IsThreeRainbowUncommonZMod apEq := by
  rw [isThreeRainbowUncommonZMod_def]
  exact lt_of_lt_of_le (by norm_num : (2 / 9 : ℝ) < (1 / 3 : ℝ)) one_third_le_liminf_rbZMod_apEq

/-- **Theorem 1.1** (`thm-main`, `arXiv_rainbow_ramsey.tex:287-296`):
the equation $x + y = 2z$ is $3$-rainbow-uncommon over both $[n]$ and $\mathbb{Z}_n$, and satisfies
the asymptotic and exact bounds (`result-n`), (`result-Zn-not`), and (`result-Zn-is`). -/
theorem thm_main :
    IsThreeRainbowUncommonIcc apEq ∧
    IsThreeRainbowUncommonZMod apEq ∧
    (∃ err : ℕ → ℝ, err =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ n : ℕ, (2 / 3 : ℝ) + err n ≤ rbIcc apEq 3 n) ∧
    (∃ err : ℕ → ℝ, err =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ n : ℕ, ¬ (3 ∣ n) →
        (1 / 3 : ℝ) - err n ≤ rbZMod apEq 3 n ∧ rbZMod apEq 3 n ≤ 2 / 3) ∧
    (∀ n : ℕ, [NeZero n] → 3 ∣ n → rbZMod apEq 3 n = 2 / 3) :=
  ⟨isThreeRainbowUncommonIcc_apEq, isThreeRainbowUncommonZMod_apEq, result_n, result_Zn_not,
    fun n _ h3 => result_Zn_is n h3⟩

end Papers.arxiv_2601_05442
