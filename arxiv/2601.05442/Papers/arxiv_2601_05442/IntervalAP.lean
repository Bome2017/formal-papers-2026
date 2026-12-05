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
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Rainbow Ramsey Multiplicity of $x + y = 2z$ over $[n]$ (`arXiv:2601.05442`, Section 2)

This module formalizes the interval $[n] = \{1, \dots, n\}$ results from Section 2 of
*Bounds on Arithmetic Rainbow Ramsey Multiplicities* (`arXiv:2601.05442v1`):

* **Lemma 2.1** (`lem_soln_n`, `arXiv_rainbow_ramsey.tex:313-324`) and **Equation (2)**
  (`card_solutionsIcc_unitCoeffEq_mul`, `arXiv_rainbow_ramsey.tex:318-320`): for $c \ge 2$,
  $|T_{[ck]}(x + y = cz)| = c k^2$, and over $[n]$ there are $n^2 / c + O(n)$ solutions to
  $x + y = c z$.
* **Equation (4)** (`modThreeColoringIcc`, `arXiv_rainbow_ramsey.tex:327-334`): the 3-coloring
  $f : [n] \to \{1, 2, 3\}$ defined by residue classes modulo 3.
* **Proof of Equation (1)** (`result_n`, `two_thirds_le_liminf_rbIcc_apEq`,
  `isThreeRainbowUncommonIcc_apEq`, `arXiv_rainbow_ramsey.tex:291, 336-347`): under
  `modThreeColoringIcc`, every solution to $x + y = 2z$ over $[n]$ is either rainbow or
  monochromatic; monochromatic solutions are characterized by $x \equiv y \pmod 6$ and have count
  $n^2 / 6 + O(n)$; rainbow solutions have count $n^2 / 3 + O(n)$; consequently
  $\mathrm{rb}_{f, [n]}(x + y = 2z) = 2/3 + o(1)$, $\mathrm{rb}_{[n]}(x + y = 2z) \ge 2/3 + o(1)$,
  and $x + y = 2z$ is $3$-rainbow-uncommon over $[n]$.
-/

public section

namespace Papers.arxiv_2601_05442

open Finset Filter Asymptotics

/-! ### Monotonicity and Residue Classes in $[n]$ -/

theorem solutionsIcc_mono (E : ThreeTermEq) {m n : ℕ} (hmn : m ≤ n) :
    solutionsIcc E m ⊆ solutionsIcc E n := by
  intro t ht
  rcases mem_solutionsIcc.mp ht with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, heq⟩
  exact mem_solutionsIcc.mpr
    ⟨⟨h1a, le_trans h1b hmn⟩, ⟨h2a, le_trans h2b hmn⟩, ⟨h3a, le_trans h3b hmn⟩, heq⟩

theorem monochromaticSolutionsIcc_mono (E : ThreeTermEq) {α : Type*} [DecidableEq α]
    (f : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    monochromaticSolutionsIcc E m f ⊆ monochromaticSolutionsIcc E n f := by
  intro t ht
  rcases mem_monochromaticSolutionsIcc.mp ht with ⟨htsol, htmono⟩
  exact mem_monochromaticSolutionsIcc.mpr ⟨solutionsIcc_mono E hmn htsol, htmono⟩

/-- Each residue class modulo $c > 0$ appears $k$ times in $[c k] = \{1, \dots, c k\}$
(`arXiv_rainbow_ramsey.tex:318`). -/
theorem card_filter_mod_eq_Icc_mul (c k r : ℕ) (hr : r < c) :
    ((Icc 1 (c * k)).filter (fun x => x % c = r)).card = k := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by omega)
  let d : ℕ := if r = 0 then c else r
  have hd_pos : 1 ≤ d := by
    dsimp [d]
    split_ifs <;> omega
  have hd_le : d ≤ c := by
    dsimp [d]
    split_ifs <;> omega
  have hd_mod : d % c = r := by
    dsimp [d]
    split_ifs with h0
    · rw [h0, Nat.mod_self]
    · exact Nat.mod_eq_of_lt hr
  have hbij : ((Icc 1 (c * k)).filter (fun x => x % c = r)).card = (range k).card := by
    symm
    refine card_bij (fun j _ => c * j + d) ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · calc
          c * j + d ≤ c * j + c := Nat.add_le_add_left hd_le _
          _ = c * (j + 1) := by ring
          _ ≤ c * k := Nat.mul_le_mul_left c hj
      · rw [Nat.mul_add_mod, hd_mod]
    · intro j₁ _ j₂ _ h
      have h' : c * j₁ = c * j₂ := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_left hc h'
    · intro x hx
      rw [mem_filter, mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hx2⟩, hmod⟩
      let j := (x - 1) / c
      have hdiv : c * j + (x - 1) % c = x - 1 := Nat.div_add_mod (x - 1) c
      have hj_lt : j < k := by
        have hck : c * k = k * c := Nat.mul_comm c k
        have hlt : x - 1 < k * c := by omega
        exact (Nat.div_lt_iff_lt_mul hc).mpr hlt
      have hrem : (x - 1) % c + 1 = d := by
        have h1 : (c * j + ((x - 1) % c + 1)) % c = r := by
          have hx_eq : c * j + ((x - 1) % c + 1) = x := by omega
          rw [hx_eq, hmod]
        rw [Nat.mul_add_mod] at h1
        have hlt : (x - 1) % c < c := Nat.mod_lt _ hc
        dsimp [d]
        split_ifs with h0
        · subst h0
          have h2 : ((x - 1) % c + 1) % c = 0 := h1
          have h3 : (x - 1) % c + 1 ≤ c := hlt
          rcases eq_or_lt_of_le h3 with heq | hlt'
          · exact heq
          · exfalso
            rw [Nat.mod_eq_of_lt hlt'] at h2
            omega
        · have h3 : (x - 1) % c + 1 ≤ c := hlt
          rcases eq_or_lt_of_le h3 with heq | hlt'
          · exfalso
            rw [heq, Nat.mod_self] at h1
            exact h0 h1.symm
          · rw [Nat.mod_eq_of_lt hlt'] at h1
            exact h1
      refine ⟨j, mem_range.mpr hj_lt, ?_⟩
      omega
  rw [hbij, card_range]

private theorem card_filter_product_eq_mul {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidablePred (fun p : α × β => P p.1 p.2)] (m : ℕ)
    (h : ∀ a ∈ s, ∀ [DecidablePred (P a)], (t.filter (P a)).card = m) :
    ((s ×ˢ t).filter (fun p => P p.1 p.2)).card = s.card * m := by
  classical
  rw [card_eq_sum_ones, sum_filter, sum_product]
  have hfiber : ∀ a ∈ s, (∑ b ∈ t, if P (a, b).1 (a, b).2 then 1 else 0) = m := by
    intro a ha
    rw [← h a ha, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl (fun b _ => ?_)
    by_cases hp : P a b <;> simp [hp]
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul]

/-! ### Lemma 2.1: Counting Solutions to $x + y = c z$ over $[n]$ -/

/-- For $c \ge 2$, any $x, y \in [n]$ with $c \mid x + y$ automatically satisfy
$(x + y) / c \in [n]$ (`arXiv_rainbow_ramsey.tex:318`). -/
theorem div_mem_Icc_of_dvd_add {c n x y : ℕ} (hc : 2 ≤ c)
    (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n) (hdvd : c ∣ x + y) :
    (x + y) / c ∈ Icc 1 n := by
  rw [mem_Icc] at hx hy ⊢
  rcases hdvd with ⟨z, hz⟩
  have hc_pos : 0 < c := by omega
  have hz_eq : (x + y) / c = z := by
    rw [hz, Nat.mul_div_right z hc_pos]
  rw [hz_eq]
  have hz_pos : 1 ≤ z := by
    by_contra h0
    have hz0 : z = 0 := by omega
    rw [hz0, mul_zero] at hz
    omega
  have hz_le : z ≤ n := by
    have h1 : c * z ≤ c * n := by
      calc
        c * z = x + y := hz.symm
        _ ≤ 2 * n := by omega
        _ ≤ c * n := Nat.mul_le_mul_right n hc
    exact Nat.le_of_mul_le_mul_left h1 hc_pos
  exact ⟨hz_pos, hz_le⟩

/-- For $c \ge 2$, solutions $(x, y, z) \in T_{[n]}(x + y = c z)$ correspond bijectively to pairs
$(x, y) \in [n]^2$ with $c \mid x + y$ (`arXiv_rainbow_ramsey.tex:318`). -/
theorem card_solutionsIcc_unitCoeffEq_eq_card_filter_dvd (c n : ℕ) (hc : 2 ≤ c) :
    (solutionsIcc (unitCoeffEq c (by omega)) n).card =
      ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => c ∣ p.1 + p.2)).card := by
  have hc_pos : 0 < c := by omega
  refine card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    rcases mem_solutionsIcc.mp ht with ⟨h1, h2, _, heq⟩
    simp only [unitCoeffEq_a, unitCoeffEq_b, unitCoeffEq_c, one_mul] at heq
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨h1, h2⟩, ⟨t.2.2, heq⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hpair
    have hx : t₁.1 = t₂.1 := congrArg (fun p : ℕ × ℕ => p.1) hpair
    have hy : t₁.2.1 = t₂.2.1 := congrArg (fun p : ℕ × ℕ => p.2) hpair
    rcases mem_solutionsIcc.mp ht₁ with ⟨_, _, _, heq₁⟩
    rcases mem_solutionsIcc.mp ht₂ with ⟨_, _, _, heq₂⟩
    simp only [unitCoeffEq_a, unitCoeffEq_b, unitCoeffEq_c, one_mul] at heq₁ heq₂
    have hz : t₁.2.2 = t₂.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left hc_pos
      rw [← heq₁, ← heq₂, hx, hy]
    rcases t₁ with ⟨x₁, y₁, z₁⟩
    rcases t₂ with ⟨x₂, y₂, z₂⟩
    dsimp at hx hy hz
    subst hx hy hz
    rfl
  · intro p hp
    rw [mem_filter, mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hdvd⟩
    have hz : (p.1 + p.2) / c ∈ Icc 1 n := div_mem_Icc_of_dvd_add hc hx hy hdvd
    refine ⟨(p.1, p.2, (p.1 + p.2) / c), ?_, rfl⟩
    rw [mem_solutionsIcc]
    simp only [unitCoeffEq_a, unitCoeffEq_b, unitCoeffEq_c, one_mul]
    exact ⟨mem_Icc.mp hx, mem_Icc.mp hy, mem_Icc.mp hz, (Nat.mul_div_cancel' hdvd).symm⟩

private theorem dvd_add_iff_mod_eq (c x y : ℕ) (hc : 0 < c) :
    c ∣ x + y ↔ y % c = (c - x % c) % c := by
  have hxlt : x % c < c := Nat.mod_lt x hc
  have hylt : y % c < c := Nat.mod_lt y hc
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases hx0 : x % c = 0
  · rw [hx0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_mod]
  · have hsub_lt : c - x % c < c := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    constructor
    · intro h
      have hsum_pos : 0 < x % c + y % c := by omega
      have hsum_lt : x % c + y % c < 2 * c := by omega
      have hdiv : c ∣ x % c + y % c := Nat.dvd_of_mod_eq_zero h
      rcases hdiv with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1
      omega
    · intro h
      have hsum : x % c + y % c = c := by omega
      rw [hsum, Nat.mod_self]

/-- **Equation (2)** (`eq-solns-[ck]`, `arXiv_rainbow_ramsey.tex:318-320`): for $c \ge 2$, the
number of solutions to $x + y = c z$ over $[c k]$ is $c k^2$. -/
theorem card_solutionsIcc_unitCoeffEq_mul (c k : ℕ) (hc : 2 ≤ c) :
    (solutionsIcc (unitCoeffEq c (by omega)) (c * k)).card = c * k ^ 2 := by
  have hc_pos : 0 < c := by omega
  rw [card_solutionsIcc_unitCoeffEq_eq_card_filter_dvd c (c * k) hc]
  have hprod :
      ((Icc 1 (c * k) ×ˢ Icc 1 (c * k)).filter (fun p => c ∣ p.1 + p.2)).card =
        (Icc 1 (c * k)).card * k := by
    refine card_filter_product_eq_mul (Icc 1 (c * k)) (Icc 1 (c * k))
      (fun x y => c ∣ x + y) k ?_
    intro x _ _
    have hfilt :
        (Icc 1 (c * k)).filter (fun y => c ∣ x + y) =
          (Icc 1 (c * k)).filter (fun y => y % c = (c - x % c) % c) := by
      ext y
      simp only [mem_filter, dvd_add_iff_mod_eq c x y hc_pos]
    rw [hfilt]
    exact card_filter_mod_eq_Icc_mul c k ((c - x % c) % c) (Nat.mod_lt _ hc_pos)
  rw [hprod, Nat.card_Icc]
  have hsub : c * k + 1 - 1 = c * k := by omega
  rw [hsub]
  ring

/-- Equation (2) in the form $(n - r)^2 / c$ where $r = n \bmod c$
(`arXiv_rainbow_ramsey.tex:319`). -/
theorem card_solutionsIcc_unitCoeffEq_sub_mod (c n : ℕ) (hc : 2 ≤ c) :
    (solutionsIcc (unitCoeffEq c (by omega)) (n - n % c)).card = (n - n % c) ^ 2 / c := by
  have hc_pos : 0 < c := by omega
  have hsub : n - n % c = c * (n / c) := by
    have := Nat.div_add_mod n c
    omega
  rw [hsub, card_solutionsIcc_unitCoeffEq_mul c (n / c) hc]
  have hsq : (c * (n / c)) ^ 2 = c * (c * (n / c) ^ 2) := by ring
  rw [hsq, Nat.mul_div_right _ hc_pos]

/-- Lower bound $c \lfloor n / c \rfloor^2 \le |T_{[n]}(x + y = c z)|$ from Lemma 2.1
(`arXiv_rainbow_ramsey.tex:318-320`). -/
theorem le_card_solutionsIcc_unitCoeffEq (c n : ℕ) (hc : 2 ≤ c) :
    c * (n / c) ^ 2 ≤ (solutionsIcc (unitCoeffEq c (by omega)) n).card := by
  rw [← card_solutionsIcc_unitCoeffEq_mul c (n / c) hc]
  exact card_le_card (solutionsIcc_mono _ (Nat.mul_div_le n c))

/-- Upper bound $|T_{[n]}(x + y = c z)| \le c (\lfloor n / c \rfloor + 1)^2$ from Lemma 2.1
(`arXiv_rainbow_ramsey.tex:318-324`). -/
theorem card_solutionsIcc_unitCoeffEq_le_succ (c n : ℕ) (hc : 2 ≤ c) :
    (solutionsIcc (unitCoeffEq c (by omega)) n).card ≤ c * (n / c + 1) ^ 2 := by
  rw [← card_solutionsIcc_unitCoeffEq_mul c (n / c + 1) hc]
  have hle : n ≤ c * (n / c + 1) := le_of_lt (Nat.lt_mul_div_succ n (by omega))
  exact card_le_card (solutionsIcc_mono _ hle)

/-- Explicit remainder upper bound $|T_{[n]}(x + y = c z)| \le c \lfloor n / c \rfloor^2 + 6 r n$
where $r = n \bmod c$, matching the $6 r n$ remainder bound in the proof of Lemma 2.1
(`arXiv_rainbow_ramsey.tex:322-324`). -/
theorem card_solutionsIcc_unitCoeffEq_le_add_six_mod_mul (c n : ℕ) (hc : 2 ≤ c) :
    (solutionsIcc (unitCoeffEq c (by omega)) n).card ≤
      c * (n / c) ^ 2 + 6 * (n % c) * n := by
  let m := c * (n / c)
  have hmn : m ≤ n := Nat.mul_div_le n c
  have hsub : n - m = n % c := by
    have := Nat.div_add_mod n c
    omega
  rw [card_solutionsIcc_unitCoeffEq_eq_card_filter_dvd c n hc]
  have hsub_fin :
      ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => c ∣ p.1 + p.2)) ⊆
        (((Icc 1 m ×ˢ Icc 1 m).filter (fun p => c ∣ p.1 + p.2)) ∪
          (Icc (m + 1) n ×ˢ Icc 1 n)) ∪
          (Icc 1 n ×ˢ Icc (m + 1) n) := by
    intro p hp
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
    rcases hp with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd⟩
    rw [mem_union, mem_union, mem_filter, mem_product, mem_product, mem_product,
      mem_Icc, mem_Icc, mem_Icc, mem_Icc, mem_Icc, mem_Icc]
    by_cases hxm : p.1 ≤ m
    · by_cases hym : p.2 ≤ m
      · exact Or.inl (Or.inl ⟨⟨⟨hx1, hxm⟩, ⟨hy1, hym⟩⟩, hdvd⟩)
      · exact Or.inr ⟨⟨hx1, hx2⟩, ⟨by omega, hy2⟩⟩
    · exact Or.inl (Or.inr ⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩⟩)
  have hcard1 :
      (((Icc 1 m ×ˢ Icc 1 m).filter (fun p => c ∣ p.1 + p.2))).card = c * (n / c) ^ 2 := by
    rw [← card_solutionsIcc_unitCoeffEq_eq_card_filter_dvd c m hc,
      card_solutionsIcc_unitCoeffEq_mul c (n / c) hc]
  have hcard2 : (Icc (m + 1) n ×ˢ Icc 1 n).card = (n % c) * n := by
    rw [card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : n + 1 - (m + 1) = n % c := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h1, h2]
  have hcard3 : (Icc 1 n ×ˢ Icc (m + 1) n).card = n * (n % c) := by
    rw [card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 1 - (m + 1) = n % c := by omega
    rw [h1, h2]
  have hle :
      ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => c ∣ p.1 + p.2)).card ≤
        c * (n / c) ^ 2 + (n % c) * n + n * (n % c) := by
    calc
      ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => c ∣ p.1 + p.2)).card
        ≤ ((((Icc 1 m ×ˢ Icc 1 m).filter (fun p => c ∣ p.1 + p.2)) ∪
            (Icc (m + 1) n ×ˢ Icc 1 n)) ∪
            (Icc 1 n ×ˢ Icc (m + 1) n)).card := card_le_card hsub_fin
      _ ≤ (((Icc 1 m ×ˢ Icc 1 m).filter (fun p => c ∣ p.1 + p.2)) ∪
            (Icc (m + 1) n ×ˢ Icc 1 n)).card +
            (Icc 1 n ×ˢ Icc (m + 1) n).card := card_union_le _ _
      _ ≤ ((Icc 1 m ×ˢ Icc 1 m).filter (fun p => c ∣ p.1 + p.2)).card +
            (Icc (m + 1) n ×ˢ Icc 1 n).card +
            (Icc 1 n ×ˢ Icc (m + 1) n).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ = c * (n / c) ^ 2 + (n % c) * n + n * (n % c) := by
          rw [hcard1, hcard2, hcard3]
  calc
    ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => c ∣ p.1 + p.2)).card
      ≤ c * (n / c) ^ 2 + (n % c) * n + n * (n % c) := hle
    _ = c * (n / c) ^ 2 + 2 * (n % c) * n := by ring
    _ ≤ c * (n / c) ^ 2 + 6 * (n % c) * n := by nlinarith

/-- General asymptotic bound: any integer sequence $F(n)$ sandwiched between
$c \lfloor n / c \rfloor^2$ and $c (\lfloor n / c \rfloor + 1)^2$ satisfies
$F(n) - n^2 / c = O(n)$. -/
private theorem isBigO_sub_sq_div_of_sandwich (F : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hlow : ∀ n, c * (n / c) ^ 2 ≤ F n)
    (hhigh : ∀ n, F n ≤ c * (n / c + 1) ^ 2) :
    (fun n : ℕ => (F n : ℝ) - (n : ℝ) ^ 2 / (c : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  refine IsBigO.of_bound (2 + (c : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let q : ℝ := ((n / c : ℕ) : ℝ)
  have hF_low : (c : ℝ) * q ^ 2 ≤ (F n : ℝ) := by
    dsimp [q]
    exact_mod_cast hlow n
  have hF_high : (F n : ℝ) ≤ (c : ℝ) * (q + 1) ^ 2 := by
    dsimp [q]
    exact_mod_cast hhigh n
  have hcq_le : (c : ℝ) * q ≤ (n : ℝ) := by
    dsimp [q]
    exact_mod_cast Nat.mul_div_le n c
  have hn_le : (n : ℝ) ≤ (c : ℝ) * (q + 1) := by
    dsimp [q]
    exact_mod_cast le_of_lt (Nat.lt_mul_div_succ n hc)
  have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_low : (c : ℝ) * q ^ 2 ≤ (n : ℝ) ^ 2 / (c : ℝ) := by
    rw [le_div_iff₀ hcR]
    have h1 : ((c : ℝ) * q) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hcR) hq_nonneg) hcq_le 2
    linarith [show (c : ℝ) * q ^ 2 * (c : ℝ) = ((c : ℝ) * q) ^ 2 by ring]
  have hsq_high : (n : ℝ) ^ 2 / (c : ℝ) ≤ (c : ℝ) * (q + 1) ^ 2 := by
    rw [div_le_iff₀ hcR]
    have h1 : (n : ℝ) ^ 2 ≤ ((c : ℝ) * (q + 1)) ^ 2 :=
      pow_le_pow_left₀ hn_nonneg hn_le 2
    linarith [show (c : ℝ) * (q + 1) ^ 2 * (c : ℝ) = ((c : ℝ) * (q + 1)) ^ 2 by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn_nonneg]
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma 2.1** (`lem-soln-n`, `arXiv_rainbow_ramsey.tex:313-324`): for $c \ge 2$, the number of
solutions to $x + y = c z$ over $[n]$ is $n^2 / c + O(n)$. -/
theorem lem_soln_n (c : ℕ) (hc : 2 ≤ c) :
    (fun n : ℕ => ((solutionsIcc (unitCoeffEq c (by omega)) n).card : ℝ) -
      (n : ℝ) ^ 2 / (c : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) :=
  isBigO_sub_sq_div_of_sandwich
    (fun n => (solutionsIcc (unitCoeffEq c (by omega)) n).card) c (by omega)
    (fun n => le_card_solutionsIcc_unitCoeffEq c n hc)
    (fun n => card_solutionsIcc_unitCoeffEq_le_succ c n hc)

/-- Specialization of Lemma 2.1 to $x + y = 2z$ (`apEq`, $c = 2$):
$|T_{[n]}(x + y = 2z)| = n^2 / 2 + O(n)$ (`arXiv_rainbow_ramsey.tex:341`). -/
theorem card_solutionsIcc_apEq_isBigO :
    (fun n : ℕ => ((solutionsIcc apEq n).card : ℝ) - (n : ℝ) ^ 2 / 2) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  simpa [unitCoeffEq_two] using lem_soln_n 2 (by decide)

/-! ### The Modulo-3 Coloring $f : [n] \to \{1, 2, 3\}$ (`3-coloring-func`) -/

/-- The 3-coloring $f(x)$ of $[n]$ sending $x \equiv 1 \pmod 3$ to $0$ (red = 1),
$x \equiv 2 \pmod 3$ to $1$ (blue = 2), and $x \equiv 0 \pmod 3$ to $2$ (green = 3)
(`arXiv_rainbow_ramsey.tex:327-334`). -/
def modThreeColoringIcc (x : ℕ) : Fin 3 :=
  ⟨(x + 2) % 3, Nat.mod_lt _ (by decide)⟩

theorem modThreeColoringIcc_def (x : ℕ) :
    modThreeColoringIcc x = ⟨(x + 2) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp]
theorem modThreeColoringIcc_val (x : ℕ) :
    (modThreeColoringIcc x).1 = (x + 2) % 3 := by rfl

theorem modThreeColoringIcc_eq_iff (x y : ℕ) :
    modThreeColoringIcc x = modThreeColoringIcc y ↔ x ≡ y [MOD 3] := by
  rw [Fin.ext_iff, modThreeColoringIcc_val, modThreeColoringIcc_val, Nat.ModEq]
  omega

/-- For $n \ge 3$, the restriction of `modThreeColoringIcc` to $[n]$ is a surjective 3-coloring
(`arXiv_rainbow_ramsey.tex:327-334`). -/
theorem isRColoring_modThreeColoringIcc {n : ℕ} (hn : 3 ≤ n) :
    IsRColoring (fun x : ↥(Icc 1 n) => modThreeColoringIcc x.1) := by
  rw [isRColoring_iff]
  intro ⟨c, hc⟩
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc3 with rfl | rfl | rfl
  · refine ⟨⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    ext
    simp
  · refine ⟨⟨2, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    ext
    simp
  · refine ⟨⟨3, mem_Icc.mpr ⟨by omega, hn⟩⟩, ?_⟩
    ext
    simp

/-! ### Proof of Equation (1) (`result-n`): Rainbow and Monochromatic Solutions of $x + y = 2z$ -/

/-- Under `modThreeColoringIcc`, there are no dichromatic solutions to $x + y = 2z$: every
solution triple is either rainbow or monochromatic (`arXiv_rainbow_ramsey.tex:339-340`). -/
theorem isRainbowTriple_or_isMonochromaticTriple_modThreeColoringIcc_of_mem_solutionsIcc_apEq
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ solutionsIcc apEq n) :
    IsRainbowTriple modThreeColoringIcc t ∨ IsMonochromaticTriple modThreeColoringIcc t := by
  rcases mem_solutionsIcc.mp ht with ⟨_, _, _, heq⟩
  simp only [apEq_a, apEq_b, apEq_c, one_mul] at heq
  simp only [isRainbowTriple_iff, isMonochromaticTriple_iff, ne_eq, Fin.ext_iff,
    modThreeColoringIcc_val]
  omega

theorem solutionsIcc_apEq_eq_rainbow_union_mono (n : ℕ) :
    solutionsIcc apEq n =
      rainbowSolutionsIcc apEq n modThreeColoringIcc ∪
        monochromaticSolutionsIcc apEq n modThreeColoringIcc := by
  ext t
  simp only [mem_union, mem_rainbowSolutionsIcc, mem_monochromaticSolutionsIcc]
  constructor
  · intro ht
    rcases isRainbowTriple_or_isMonochromaticTriple_modThreeColoringIcc_of_mem_solutionsIcc_apEq ht
      with hrb | hmono
    · exact Or.inl ⟨ht, hrb⟩
    · exact Or.inr ⟨ht, hmono⟩
  · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht

/-- Under `modThreeColoringIcc`, $|T_{[n]}(x + y = 2z)| = |\mathrm{Rb}_f(E)| + |\mathrm{M}_f(E)|$
(`arXiv_rainbow_ramsey.tex:339`). -/
theorem card_solutionsIcc_apEq_eq_rainbow_add_mono (n : ℕ) :
    (solutionsIcc apEq n).card =
      (rainbowSolutionsIcc apEq n modThreeColoringIcc).card +
        (monochromaticSolutionsIcc apEq n modThreeColoringIcc).card := by
  conv_lhs => rw [solutionsIcc_apEq_eq_rainbow_union_mono n]
  exact card_union_of_disjoint
    (disjoint_rainbow_monochromatic_Icc apEq n modThreeColoringIcc)

/-- A solution $(x, y, z) \in T_{[n]}(x + y = 2z)$ is monochromatic under `modThreeColoringIcc`
if and only if $x \equiv y \pmod 6$ (`arXiv_rainbow_ramsey.tex:341-342`). -/
theorem isMonochromaticTriple_modThreeColoringIcc_iff_modEq_six
    {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ solutionsIcc apEq n) :
    IsMonochromaticTriple modThreeColoringIcc t ↔ t.1 ≡ t.2.1 [MOD 6] := by
  rcases mem_solutionsIcc.mp ht with ⟨_, _, _, heq⟩
  simp only [apEq_a, apEq_b, apEq_c, one_mul] at heq
  simp only [isMonochromaticTriple_iff, Fin.ext_iff, modThreeColoringIcc_val, Nat.ModEq]
  omega

/-- Bijection between monochromatic solutions to $x + y = 2z$ over $[n]$ under
`modThreeColoringIcc` and pairs $(x, y) \in [n]^2$ with $x \equiv y \pmod 6$
(`arXiv_rainbow_ramsey.tex:341-343`). -/
theorem card_monochromaticSolutionsIcc_apEq_eq_card_filter_mod_six (n : ℕ) :
    (monochromaticSolutionsIcc apEq n modThreeColoringIcc).card =
      ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 % 6 = p.2 % 6)).card := by
  refine card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    rcases mem_monochromaticSolutionsIcc.mp ht with ⟨htsol, htmono⟩
    have hmod6 : t.1 % 6 = t.2.1 % 6 :=
      (isMonochromaticTriple_modThreeColoringIcc_iff_modEq_six htsol).mp htmono
    rcases mem_solutionsIcc.mp htsol with ⟨h1, h2, _, _⟩
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨h1, h2⟩, hmod6⟩
  · intro t₁ ht₁ t₂ ht₂ hpair
    have hx : t₁.1 = t₂.1 := congrArg (fun p : ℕ × ℕ => p.1) hpair
    have hy : t₁.2.1 = t₂.2.1 := congrArg (fun p : ℕ × ℕ => p.2) hpair
    rcases mem_monochromaticSolutionsIcc.mp ht₁ with ⟨htsol₁, _⟩
    rcases mem_monochromaticSolutionsIcc.mp ht₂ with ⟨htsol₂, _⟩
    rcases mem_solutionsIcc.mp htsol₁ with ⟨_, _, _, heq₁⟩
    rcases mem_solutionsIcc.mp htsol₂ with ⟨_, _, _, heq₂⟩
    simp only [apEq_a, apEq_b, apEq_c, one_mul] at heq₁ heq₂
    rcases t₁ with ⟨x₁, y₁, z₁⟩
    rcases t₂ with ⟨x₂, y₂, z₂⟩
    dsimp at hx hy heq₁ heq₂
    have hz : z₁ = z₂ := by omega
    subst hx hy hz
    rfl
  · intro p hp
    rw [mem_filter, mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hmod6⟩
    have hdvd2 : 2 ∣ p.1 + p.2 := by omega
    have hz : (p.1 + p.2) / 2 ∈ Icc 1 n := div_mem_Icc_of_dvd_add (by decide) hx hy hdvd2
    have htsol : (p.1, p.2, (p.1 + p.2) / 2) ∈ solutionsIcc apEq n := by
      rw [mem_solutionsIcc]
      simp only [apEq_a, apEq_b, apEq_c, one_mul]
      exact ⟨mem_Icc.mp hx, mem_Icc.mp hy, mem_Icc.mp hz, (Nat.mul_div_cancel' hdvd2).symm⟩
    refine ⟨(p.1, p.2, (p.1 + p.2) / 2), ?_, rfl⟩
    rw [mem_monochromaticSolutionsIcc]
    exact ⟨htsol, (isMonochromaticTriple_modThreeColoringIcc_iff_modEq_six htsol).mpr hmod6⟩

/-- On $[6 k]$, each of the 6 residue classes modulo 6 has size $k$, giving $6 k^2$ monochromatic
solutions to $x + y = 2z$ under `modThreeColoringIcc` (`arXiv_rainbow_ramsey.tex:342-343`). -/
theorem card_monochromaticSolutionsIcc_apEq_mul_six (k : ℕ) :
    (monochromaticSolutionsIcc apEq (6 * k) modThreeColoringIcc).card = 6 * k ^ 2 := by
  rw [card_monochromaticSolutionsIcc_apEq_eq_card_filter_mod_six (6 * k)]
  have hprod :
      ((Icc 1 (6 * k) ×ˢ Icc 1 (6 * k)).filter (fun p => p.1 % 6 = p.2 % 6)).card =
        (Icc 1 (6 * k)).card * k := by
    refine card_filter_product_eq_mul (Icc 1 (6 * k)) (Icc 1 (6 * k))
      (fun x y => x % 6 = y % 6) k ?_
    intro x _ _
    have hfilt :
        (Icc 1 (6 * k)).filter (fun y => x % 6 = y % 6) =
          (Icc 1 (6 * k)).filter (fun y => y % 6 = x % 6) := by
      ext y
      simp only [mem_filter, eq_comm]
    rw [hfilt]
    exact card_filter_mod_eq_Icc_mul 6 k (x % 6) (Nat.mod_lt _ (by decide))
  rw [hprod, Nat.card_Icc]
  have hsub : 6 * k + 1 - 1 = 6 * k := by omega
  rw [hsub]
  ring

theorem le_card_monochromaticSolutionsIcc_apEq (n : ℕ) :
    6 * (n / 6) ^ 2 ≤ (monochromaticSolutionsIcc apEq n modThreeColoringIcc).card := by
  rw [← card_monochromaticSolutionsIcc_apEq_mul_six (n / 6)]
  exact card_le_card
    (monochromaticSolutionsIcc_mono apEq modThreeColoringIcc (Nat.mul_div_le n 6))

theorem card_monochromaticSolutionsIcc_apEq_le (n : ℕ) :
    (monochromaticSolutionsIcc apEq n modThreeColoringIcc).card ≤ 6 * (n / 6 + 1) ^ 2 := by
  rw [← card_monochromaticSolutionsIcc_apEq_mul_six (n / 6 + 1)]
  have hle : n ≤ 6 * (n / 6 + 1) := le_of_lt (Nat.lt_mul_div_succ n (by decide))
  exact card_le_card (monochromaticSolutionsIcc_mono apEq modThreeColoringIcc hle)

/-- The number of monochromatic solutions to $x + y = 2z$ over $[n]$ under `modThreeColoringIcc`
is $n^2 / 6 + O(n)$ (`arXiv_rainbow_ramsey.tex:342-343`). -/
theorem card_monochromaticSolutionsIcc_apEq_isBigO :
    (fun n : ℕ => ((monochromaticSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) -
      (n : ℝ) ^ 2 / 6) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  simpa using isBigO_sub_sq_div_of_sandwich
    (fun n => (monochromaticSolutionsIcc apEq n modThreeColoringIcc).card) 6 (by decide)
    le_card_monochromaticSolutionsIcc_apEq
    card_monochromaticSolutionsIcc_apEq_le

/-- The number of rainbow solutions to $x + y = 2z$ over $[n]$ under `modThreeColoringIcc`
is $n^2 / 3 + O(n)$ (`arXiv_rainbow_ramsey.tex:344`). -/
theorem card_rainbowSolutionsIcc_apEq_isBigO :
    (fun n : ℕ => ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) -
      (n : ℝ) ^ 2 / 3) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hsub := card_solutionsIcc_apEq_isBigO.sub card_monochromaticSolutionsIcc_apEq_isBigO
  refine hsub.congr_left ?_
  intro n
  have hcard :
      ((solutionsIcc apEq n).card : ℝ) =
        ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) +
          ((monochromaticSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) := by
    exact_mod_cast card_solutionsIcc_apEq_eq_rainbow_add_mono n
  linarith

/-! ### Rainbow Proportion and Main Interval Bound (`result-n`) -/

private theorem isLittleO_natCast_sq :
    (fun n : ℕ => (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isLittleO_iff_tendsto']
  · have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sq, div_mul_eq_div_div, div_self hn0, one_div]
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact False.elim (pow_ne_zero 2 hn0 h0)

private theorem tendsto_div_sq_of_sub_isBigO (F : ℕ → ℝ) (a : ℝ)
    (hO : (fun n : ℕ => F n - (n : ℝ) ^ 2 / a) =O[atTop] (fun n : ℕ => (n : ℝ))) :
    Tendsto (fun n : ℕ => F n / (n : ℝ) ^ 2) atTop (nhds (1 / a)) := by
  have ho : (fun n : ℕ => F n - (n : ℝ) ^ 2 / a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
    hO.trans_isLittleO isLittleO_natCast_sq
  have h0 : Tendsto (fun n : ℕ => (F n - (n : ℝ) ^ 2 / a) / (n : ℝ) ^ 2) atTop (nhds 0) := by
    refine (isLittleO_iff_tendsto' ?_).mp ho
    filter_upwards [eventually_ge_atTop 1] with n hn hsq0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact False.elim (pow_ne_zero 2 hn0 hsq0)
  have hadd := h0.add (tendsto_const_nhds (x := 1 / a))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [sub_div, div_right_comm, div_self hn0, sub_add_cancel]

/-- The rainbow proportion $\mathrm{rb}_{f, [n]}(x + y = 2z)$ under `modThreeColoringIcc` converges
to $2 / 3$ as $n \to \infty$ (`arXiv_rainbow_ramsey.tex:345-346`). -/
theorem tendsto_rbIccOf_apEq_modThreeColoringIcc :
    Filter.Tendsto (fun n : ℕ => rbIccOf apEq n modThreeColoringIcc) atTop (nhds (2 / 3 : ℝ)) := by
  have hnum :
      Tendsto (fun n : ℕ =>
        ((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) / (n : ℝ) ^ 2)
        atTop (nhds (1 / 3 : ℝ)) :=
    tendsto_div_sq_of_sub_isBigO _ 3 card_rainbowSolutionsIcc_apEq_isBigO
  have hden :
      Tendsto (fun n : ℕ => ((solutionsIcc apEq n).card : ℝ) / (n : ℝ) ^ 2)
        atTop (nhds (1 / 2 : ℝ)) :=
    tendsto_div_sq_of_sub_isBigO _ 2 card_solutionsIcc_apEq_isBigO
  have hdiv :
      Tendsto (fun n : ℕ =>
        (((rainbowSolutionsIcc apEq n modThreeColoringIcc).card : ℝ) / (n : ℝ) ^ 2) /
          (((solutionsIcc apEq n).card : ℝ) / (n : ℝ) ^ 2))
        atTop (nhds ((1 / 3 : ℝ) / (1 / 2 : ℝ))) :=
    hnum.div hden (by norm_num)
  have hval : (1 / 3 : ℝ) / (1 / 2 : ℝ) = (2 / 3 : ℝ) := by norm_num
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [rbIccOf_def, div_div_div_cancel_right₀ hn0]

/-- Asymptotic form $\mathrm{rb}_{f, [n]}(x + y = 2z) - 2 / 3 = o(1)$
(`arXiv_rainbow_ramsey.tex:345-346`). -/
theorem rbIccOf_apEq_modThreeColoringIcc_sub_two_thirds_isLittleO :
    (fun n : ℕ => rbIccOf apEq n modThreeColoringIcc - (2 / 3 : ℝ)) =o[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  have h := tendsto_rbIccOf_apEq_modThreeColoringIcc.sub (tendsto_const_nhds (x := (2 / 3 : ℝ)))
  simpa using h

/-- **Equation (1)** (`result-n`, `arXiv_rainbow_ramsey.tex:291, 345-346`):
$2 / 3 + o(1) \le \mathrm{rb}_{[n]}(x + y = 2z)$. -/
theorem result_n :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ n : ℕ, (2 / 3 : ℝ) + err n ≤ rbIcc apEq 3 n := by
  refine ⟨fun n => rbIccOf apEq n modThreeColoringIcc - (2 / 3 : ℝ),
    rbIccOf_apEq_modThreeColoringIcc_sub_two_thirds_isLittleO, ?_⟩
  intro n
  rw [add_sub_cancel]
  exact rbIccOf_le_rbIcc apEq modThreeColoringIcc

/-- Limit inferior formulation of Equation (1):
$2 / 3 \le \liminf_{n \to \infty} \mathrm{rb}_{[n]}(x + y = 2z)$
(`arXiv_rainbow_ramsey.tex:291, 345-346`). -/
theorem two_thirds_le_liminf_rbIcc_apEq :
    (2 / 3 : ℝ) ≤ Filter.liminf (rbIcc apEq 3) atTop := by
  refine le_of_forall_lt ?_
  intro c hc
  let c' : ℝ := (c + 2 / 3) / 2
  have hcc' : c < c' := by dsimp [c']; linarith
  have hc' : c' < 2 / 3 := by dsimp [c']; linarith
  have hev : ∀ᶠ n in atTop, c' < rbIccOf apEq n modThreeColoringIcc :=
    tendsto_rbIccOf_apEq_modThreeColoringIcc.eventually (eventually_gt_nhds hc')
  have hev_le : ∀ᶠ n in atTop, c' ≤ rbIcc apEq 3 n := by
    filter_upwards [hev] with n hn
    exact le_trans (le_of_lt hn) (rbIccOf_le_rbIcc apEq modThreeColoringIcc)
  exact lt_of_lt_of_le hcc' (le_liminf_rbIcc_of_eventually_le apEq hev_le)

/-- **Theorem 1.1 (interval part)** (`thm-main`, `arXiv_rainbow_ramsey.tex:287-291`):
the equation $x + y = 2z$ is $3$-rainbow-uncommon over $[n]$. -/
theorem isThreeRainbowUncommonIcc_apEq : IsThreeRainbowUncommonIcc apEq := by
  rw [isThreeRainbowUncommonIcc_def]
  exact lt_of_lt_of_le (by norm_num : (2 / 9 : ℝ) < (2 / 3 : ℝ))
    two_thirds_le_liminf_rbIcc_apEq

end Papers.arxiv_2601_05442
