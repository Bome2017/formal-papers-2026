module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Nyadjo Fonga, "The Multiplicative
   Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets",
   arXiv:2608.27802, https://arxiv.org/abs/2608.27802. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_27802/README.md.
-/

public import Papers.arxiv_2608_27802.Defs

/-!
# Finite Exact Search for the Optimal $p$-Adic Valuation Bound

This module formalizes Section 4 (`sec:sharp`) of Patrick Nyadjo Fonga, *The Multiplicative
Persistence Conjecture: Resolving the $2$-Adic Obstruction for Nonzero Even Targets*
(`arXiv:2608.27802`), proving under standard Lean axioms that the maximum $p$-adic valuation
attained on the prescribed-digit family $\mathcal{A}_b(\nu)$ is computed exactly by a finite
well-founded recursion.

## Main declarations

- `Papers.arxiv_2608_27802.initialPartialSum`: the initial partial sum
  $T_d = (b - 1)(d - 1) - 1$ obtained after placing a units digit $d$.
- `Papers.arxiv_2608_27802.exactValSearch`: the finite recursive search function
  $\mathfrak{V}(\mathcal{M}, a, T)$ terminating on $\lvert\mathcal{M}\rvert$.
- `Papers.arxiv_2608_27802.exactValSearch_zero`,
  `Papers.arxiv_2608_27802.exactValSearch_ne_zero`: the terminal and recursive equations
  `eq:recursive-terminal` and `eq:recursive-sharp`.
- `Papers.arxiv_2608_27802.exactMaxVal`: the finite exact maximum over all valid initial
  units digits $d \in \mathcal{D}$ with $p \mid d$.
- `Papers.arxiv_2608_27802.padicValNat_le_exactMaxVal`,
  `Papers.arxiv_2608_27802.exists_mem_fixedDigitFamily_padicValNat_eq_exactMaxVal`,
  `Papers.arxiv_2608_27802.isGreatest_padicValNat_exactMaxVal`,
  `Papers.arxiv_2608_27802.sSup_padicValNat_eq_exactMaxVal`:
  Theorem `thm:exact-search` and equation `eq:exact-max`.

## Source correspondence

- `main.tex` (`arXiv:2608.27802`), Section 4 (`sec:sharp`,
  lines 747--940):
  - Initial partial sum $T_d = (b - 1)(d - 1) - 1$ (lines 903, 920): `initialPartialSum`.
  - Recursive search $\mathfrak{V}(\mathcal{M}, a, T)$ and equations `eq:recursive-sharp`
    (lines 856--869) and `eq:recursive-terminal` (lines 877--887): `exactValSearch`,
    `exactValSearch_ne_zero`, `exactValSearch_zero`.
  - Theorem `thm:exact-search` and equation `eq:exact-max` (lines 911--939): `exactMaxVal`,
    `padicValNat_le_exactMaxVal`, `exists_mem_fixedDigitFamily_padicValNat_eq_exactMaxVal`,
    `isGreatest_padicValNat_exactMaxVal`, `sSup_padicValNat_eq_exactMaxVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27802

/-! ### 1. Initial Partial Sum and Recursive Search Function $\mathfrak{V}$ -/

/-- The initial partial sum `T_d = (b - 1) * (d - 1) - 1` produced when an exceptional digit `d`
is placed at position `0` in base `b`. -/
def initialPartialSum (b d : ℕ) : ℕ :=
  (b - 1) * (d - 1) - 1

/-- Definitional equality for `initialPartialSum`. -/
theorem initialPartialSum_def (b d : ℕ) :
    initialPartialSum b d = (b - 1) * (d - 1) - 1 := by
  rfl

/-- For base `3 ≤ b` and an exceptional digit `2 ≤ d`, the initial partial sum `T_d` is positive.
-/
theorem initialPartialSum_pos {b d : ℕ} (hb : 3 ≤ b) (hd : 2 ≤ d) :
    0 < initialPartialSum b d := by
  rw [initialPartialSum_def]
  have hprod : 2 ≤ (b - 1) * (d - 1) := by
    calc
      2 = 2 * 1 := by norm_num
      _ ≤ (b - 1) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The finite recursive exact search `𝔙(ℳ, a, T)` computing the largest final `p`-adic valuation
obtainable from state `(ℳ, a, T)`, where `ℳ` is the multiset of remaining exceptional digits,
`a` is the largest occupied position, and `T` is the current partial sum. -/
noncomputable def exactValSearch (p b : ℕ) (M : Multiset ℕ) (a T : ℕ) : ℕ :=
  if hM : M = 0 then
    max (padicValNat p T)
      ((Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun L ↦
        padicValNat p (T + b ^ L))
  else
    max (padicValNat p T)
      (M.toFinset.attach.sup fun d ↦
        (Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun t ↦
          exactValSearch p b (M.erase d.1) t (T + (b - 1) * (d.1 - 1) * b ^ t))
termination_by M.card
decreasing_by
  have hmem : d.1 ∈ M := Multiset.mem_toFinset.mp d.2
  rw [Multiset.card_erase_of_mem hmem]
  exact Nat.pred_lt (Multiset.card_pos.mpr hM).ne'

private lemma finset_sup_attach {α : Type*} (s : Finset α) (f : α → ℕ) :
    s.attach.sup (fun x ↦ f x.1) = s.sup f :=
  le_antisymm
    (Finset.sup_le fun x _ ↦ Finset.le_sup (f := f) x.2)
    (Finset.sup_le fun x hx ↦
      Finset.le_sup (f := fun y : {y // y ∈ s} ↦ f y.1) (Finset.mem_attach s ⟨x, hx⟩))

/-- Terminal unfolding equation for `exactValSearch` when no exceptional digits remain. -/
@[simp]
theorem exactValSearch_zero (p b a T : ℕ) :
    exactValSearch p b 0 a T =
      max (padicValNat p T)
        ((Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun L ↦
          padicValNat p (T + b ^ L)) := by
  rw [exactValSearch]
  simp

/-- Nonterminal unfolding equation for `exactValSearch` when `M ≠ 0`. -/
theorem exactValSearch_ne_zero {p b : ℕ} {M : Multiset ℕ} (hM : M ≠ 0) (a T : ℕ) :
    exactValSearch p b M a T =
      max (padicValNat p T)
        (M.toFinset.sup fun d ↦
          (Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun t ↦
            exactValSearch p b (M.erase d) t (T + (b - 1) * (d - 1) * b ^ t)) := by
  rw [exactValSearch]
  simp only [hM, ↓reduceDIte]
  congr 1
  exact finset_sup_attach M.toFinset fun d ↦
    (Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun t ↦
      exactValSearch p b (M.erase d) t (T + (b - 1) * (d - 1) * b ^ t)

/-- The current partial-sum valuation `padicValNat p T` never exceeds `exactValSearch p b M a T`.
-/
theorem le_exactValSearch_self (p b : ℕ) (M : Multiset ℕ) (a T : ℕ) :
    padicValNat p T ≤ exactValSearch p b M a T := by
  by_cases hM : M = 0
  · subst hM
    rw [exactValSearch_zero]
    exact le_max_left _ _
  · rw [exactValSearch_ne_zero hM]
    exact le_max_left _ _

/-- When no relevant position satisfies `a < t ≤ padicValNat p T / padicValNat p b`, the recursive
search stabilizes immediately at `padicValNat p T`. -/
theorem exactValSearch_eq_self_of_div_le {p b : ℕ} (M : Multiset ℕ) {a T : ℕ}
    (hle : padicValNat p T / padicValNat p b ≤ a) :
    exactValSearch p b M a T = padicValNat p T := by
  have hempty : Finset.Ioc a (padicValNat p T / padicValNat p b) = ∅ :=
    Finset.Ioc_eq_empty (not_lt.mpr hle)
  by_cases hM : M = 0
  · subst hM
    rw [exactValSearch_zero, hempty]
    simp
  · rw [exactValSearch_ne_zero hM, hempty]
    have hsup : (M.toFinset.sup fun d ↦ (∅ : Finset ℕ).sup fun t ↦
        exactValSearch p b (M.erase d) t (T + (b - 1) * (d - 1) * b ^ t)) = 0 := by
      simp
    rw [hsup]
    simp

/-- One-step lower bound for a relevant terminal leading position `L`. -/
theorem padicValNat_add_pow_le_exactValSearch_zero {p b a T L : ℕ}
    (haL : a < L) (hLle : L ≤ padicValNat p T / padicValNat p b) :
    padicValNat p (T + b ^ L) ≤ exactValSearch p b 0 a T := by
  rw [exactValSearch_zero]
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup (f := fun j ↦ padicValNat p (T + b ^ j)) (Finset.mem_Ioc.mpr ⟨haL, hLle⟩)

/-- One-step lower bound for a relevant digit placement `(d, t)`. -/
theorem exactValSearch_erase_le {p b a T d t : ℕ} {M : Multiset ℕ}
    (hd : d ∈ M) (hat : a < t) (htle : t ≤ padicValNat p T / padicValNat p b) :
    exactValSearch p b (M.erase d) t (T + (b - 1) * (d - 1) * b ^ t) ≤
      exactValSearch p b M a T := by
  have hM : M ≠ 0 := fun h0 ↦ by simp [h0] at hd
  rw [exactValSearch_ne_zero hM]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (f := fun x ↦
      (Finset.Ioc a (padicValNat p T / padicValNat p b)).sup fun s ↦
        exactValSearch p b (M.erase x) s (T + (b - 1) * (x - 1) * b ^ s))
    (Multiset.mem_toFinset.mpr hd))
  exact Finset.le_sup (f := fun s ↦
      exactValSearch p b (M.erase d) s (T + (b - 1) * (d - 1) * b ^ s))
    (Finset.mem_Ioc.mpr ⟨hat, htle⟩)

/-- The finite exact maximum valuation over the prescribed-digit family `FixedDigitFamily b ν`,
taking the maximum of `0` and `𝔙(𝒟 \ {d}, 0, T_d)` over all `d ∈ 𝒟` divisible by `p`. -/
noncomputable def exactMaxVal (p b : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ((exceptionalMultiset b ν).toFinset.filter (p ∣ ·)).sup fun d ↦
    exactValSearch p b ((exceptionalMultiset b ν).erase d) 0 (initialPartialSum b d)

/-- Definitional equality for `exactMaxVal`. -/
theorem exactMaxVal_def (p b : ℕ) (ν : ℕ → ℕ) :
    exactMaxVal p b ν =
      ((exceptionalMultiset b ν).toFinset.filter (p ∣ ·)).sup fun d ↦
        exactValSearch p b ((exceptionalMultiset b ν).erase d) 0 (initialPartialSum b d) := by
  rfl

/-- `exactMaxVal p b ν` depends only on the values of `ν` on `{2, ..., b - 1}`. -/
theorem exactMaxVal_eq_of_eqOn {p b : ℕ} {ν₁ ν₂ : ℕ → ℕ}
    (h : ∀ d, 2 ≤ d → d < b → ν₁ d = ν₂ d) :
    exactMaxVal p b ν₁ = exactMaxVal p b ν₂ := by
  rw [exactMaxVal_def, exactMaxVal_def, exceptionalMultiset_eq_of_eqOn h]

/-- Each initial units digit `d ∈ exceptionalMultiset b ν` with `p ∣ d` yields a lower bound on
`exactMaxVal p b ν`. -/
theorem exactValSearch_le_exactMaxVal {p b d : ℕ} {ν : ℕ → ℕ}
    (hd : d ∈ exceptionalMultiset b ν) (hpd : p ∣ d) :
    exactValSearch p b ((exceptionalMultiset b ν).erase d) 0 (initialPartialSum b d) ≤
      exactMaxVal p b ν := by
  rw [exactMaxVal_def]
  exact Finset.le_sup (f := fun x ↦
      exactValSearch p b ((exceptionalMultiset b ν).erase x) 0 (initialPartialSum b x))
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hd, hpd⟩)

/-! ### 2. Combinatorial and Arithmetic Helpers for State Transitions -/

private lemma fin_univ_val_map_succ {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) :
    Finset.univ.val.map f = f 0 ::ₘ Finset.univ.val.map (fun i : Fin k ↦ f i.succ) := by
  have huniv : (Finset.univ : Finset (Fin (k + 1))).val =
      0 ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.succ := by
    rw [Fin.univ_succ]
    rfl
  rw [huniv, Multiset.map_cons, Multiset.map_map]
  rfl

private lemma fin_univ_val_map_cons {α : Type*} {k : ℕ} (a : α) (f : Fin k → α) :
    Finset.univ.val.map (Fin.cons a f) = a ::ₘ Finset.univ.val.map f := by
  rw [fin_univ_val_map_succ]
  simp

private lemma fin_univ_val_map_erase {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin (k + 1) → α) :
    (Finset.univ.val.map f).erase (f 0) = Finset.univ.val.map (fun i : Fin k ↦ f i.succ) := by
  rw [fin_univ_val_map_succ, Multiset.erase_cons_head]

private lemma fin_univ_val_map_eq_ofFn {α : Type*} :
    ∀ {k : ℕ} (f : Fin k → α), Finset.univ.val.map f = (List.ofFn f : Multiset α)
  | 0, f => by simp
  | k + 1, f => by
    rw [fin_univ_val_map_succ, List.ofFn_succ,
      fin_univ_val_map_eq_ofFn (fun i : Fin k ↦ f i.succ)]
    rfl

private lemma fin_univ_val_map_cast {α : Type*} {m n : ℕ} (h : m = n) (f : Fin n → α) :
    Finset.univ.val.map (fun i : Fin m ↦ f (Fin.cast h i)) = Finset.univ.val.map f := by
  subst h
  rfl

private lemma sum_cast_fin {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin n → α) :
    ∑ i : Fin m, f (Fin.cast h i) = ∑ i : Fin n, f i := by
  subst h
  rfl

private lemma padicValNat_eq_zero_of_not_dvd {p x : ℕ} (h : ¬ p ∣ x) : padicValNat p x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma sum_add_pow_eq_mul_pow {b k s L : ℕ}
    {t d : Fin k → ℕ} (ht : ∀ i, s ≤ t i) (hL : s ≤ L) :
    (∑ i : Fin k, (b - 1) * (d i - 1) * b ^ t i) + b ^ L =
      ((∑ i : Fin k, (b - 1) * (d i - 1) * b ^ (t i - s)) + b ^ (L - s)) * b ^ s := by
  rw [add_mul, Finset.sum_mul, ← pow_add, Nat.sub_add_cancel hL]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (b - 1) * (d i - 1) * b ^ t i
      = (b - 1) * (d i - 1) * (b ^ (t i - s) * b ^ s) := by
          rw [← pow_add, Nat.sub_add_cancel (ht i)]
    _ = (b - 1) * (d i - 1) * b ^ (t i - s) * b ^ s := by ring

private lemma initialPartialSum_add_sum_add_pow {b d₀ L S : ℕ} (hb : 3 ≤ b) (hd₀ : 2 ≤ d₀) :
    (b ^ L - 1) + ((b - 1) * (d₀ - 1) * b ^ 0 + S) =
      initialPartialSum b d₀ + S + b ^ L := by
  rw [pow_zero, mul_one, initialPartialSum_def]
  have hpow : 1 ≤ b ^ L := Nat.one_le_pow L b (by omega)
  have hprod : 2 ≤ (b - 1) * (d₀ - 1) := by
    calc
      2 = 2 * 1 := by norm_num
      _ ≤ (b - 1) * (d₀ - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma strictMono_cons {k : ℕ} {a : ℕ} {t : Fin k → ℕ}
    (ht : StrictMono t) (ha : ∀ i, a < t i) :
    StrictMono (Fin.cons a t : Fin (k + 1) → ℕ) := by
  refine Fin.cases ?_ (fun i ↦ ?_)
  · refine Fin.cases ?_ (fun j ↦ ?_)
    · intro hij
      exact absurd hij (lt_irrefl _)
    · intro _
      simpa using ha j
  · refine Fin.cases ?_ (fun j ↦ ?_)
    · intro hij
      exact absurd hij (not_lt_of_ge (Fin.zero_le _))
    · intro hij
      simp only [Fin.cons_succ]
      exact ht (Fin.succ_lt_succ_iff.mp hij)

/-! ### 3. State-Level Upper Bound and Global Upper Bound -/

/-- State-level upper bound: every valid completion of a state `(M, a, T)` with `0 < T` has
final `p`-adic valuation at most `exactValSearch p b M a T`. -/
theorem padicValNat_le_exactValSearch {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) :
    ∀ {k : ℕ} {M : Multiset ℕ} {a T L : ℕ} {t d : Fin k → ℕ},
      0 < T →
      StrictMono t →
      (∀ i, a < t i) →
      a < L →
      (∀ i, t i < L) →
      Finset.univ.val.map d = M →
      padicValNat p (T + (∑ i : Fin k, (b - 1) * (d i - 1) * b ^ t i) + b ^ L) ≤
        exactValSearch p b M a T
  | 0, M, a, T, L, t, d, hT, _, _, haL, _, hmap => by
    have hM0 : M = 0 := by simpa using hmap.symm
    subst hM0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have he_pos : 0 < padicValNat p b := padicValNat_base_pos hp hb hpb
    by_cases hLle : L ≤ padicValNat p T / padicValNat p b
    · exact padicValNat_add_pow_le_exactValSearch_zero haL hLle
    · have hgt : padicValNat p T < padicValNat p b * L := by
        have hlt : padicValNat p T / padicValNat p b < L := Nat.lt_of_not_ge hLle
        have hmul : padicValNat p T < L * padicValNat p b :=
          (Nat.div_lt_iff_lt_mul he_pos).mp hlt
        linarith
      have hstab : padicValNat p (T + b ^ L) = padicValNat p T := by
        simpa using valuation_control_nat hp hb hT (by omega : 0 < 1)
          (by omega : padicValNat p b * L + padicValNat p 1 > padicValNat p T)
      rw [hstab]
      exact le_exactValSearch_self p b 0 a T
  | k + 1, M, a, T, L, t, d, hT, ht_mono, ht_gt, _, htL, hmap => by
    have he_pos : 0 < padicValNat p b := padicValNat_base_pos hp hb hpb
    by_cases ht0_le : t 0 ≤ padicValNat p T / padicValNat p b
    · have hd0_mem : d 0 ∈ M := by
        rw [← hmap]
        exact Multiset.mem_map_of_mem d (Finset.mem_univ (0 : Fin (k + 1)))
      let t' : Fin k → ℕ := fun i ↦ t i.succ
      let d' : Fin k → ℕ := fun i ↦ d i.succ
      let T' : ℕ := T + (b - 1) * (d 0 - 1) * b ^ t 0
      have hT' : 0 < T' := by omega
      have ht'_mono : StrictMono t' := fun i j hij ↦ ht_mono (Fin.succ_lt_succ_iff.mpr hij)
      have ht'_gt : ∀ i, t 0 < t' i := fun i ↦ ht_mono (Fin.succ_pos i)
      have ht0_lt_L : t 0 < L := htL 0
      have ht'_lt_L : ∀ i, t' i < L := fun i ↦ htL i.succ
      have hmap' : Finset.univ.val.map d' = M.erase (d 0) := by
        rw [← hmap, fin_univ_val_map_erase]
      have hsum_eq :
          T + (∑ i : Fin (k + 1), (b - 1) * (d i - 1) * b ^ t i) + b ^ L =
            T' + (∑ i : Fin k, (b - 1) * (d' i - 1) * b ^ t' i) + b ^ L := by
        rw [Fin.sum_univ_succ]
        dsimp only [T', d', t']
        omega
      rw [hsum_eq]
      exact le_trans
        (padicValNat_le_exactValSearch hp hb hpb hT' ht'_mono ht'_gt ht0_lt_L ht'_lt_L hmap')
        (exactValSearch_erase_le hd0_mem (ht_gt 0) ht0_le)
    · have hgt : padicValNat p T < padicValNat p b * t 0 := by
        have hlt : padicValNat p T / padicValNat p b < t 0 := Nat.lt_of_not_ge ht0_le
        have hmul : padicValNat p T < t 0 * padicValNat p b :=
          (Nat.div_lt_iff_lt_mul he_pos).mp hlt
        linarith
      have ht_ge : ∀ i, t 0 ≤ t i := fun i ↦ ht_mono.monotone (Fin.zero_le i)
      have hfact := sum_add_pow_eq_mul_pow (b := b) (d := d) ht_ge (htL 0).le
      let C : ℕ := (∑ i : Fin (k + 1), (b - 1) * (d i - 1) * b ^ (t i - t 0)) + b ^ (L - t 0)
      have hC_pos : 0 < C := by
        have hpow_pos : 0 < b ^ (L - t 0) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        omega
      have hrew :
          T + (∑ i : Fin (k + 1), (b - 1) * (d i - 1) * b ^ t i) + b ^ L =
            T + C * b ^ t 0 := by
        rw [add_assoc, hfact]
      rw [hrew, valuation_control_nat hp hb hT hC_pos (by omega)]
      exact le_exactValSearch_self p b M a T

/-- Every `x ∈ FixedDigitFamily b ν` satisfies `padicValNat p x ≤ exactMaxVal p b ν`. -/
theorem padicValNat_le_exactMaxVal {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (hx : x ∈ FixedDigitFamily b ν) :
    padicValNat p x ≤ exactMaxVal p b ν := by
  by_cases hpx : p ∣ x
  · have hx_pos : 0 < x := (mem_fixedDigitFamily_iff.mp hx).1
    obtain ⟨_, r, d, hr_mono, hr_lt, hd_bounds, hd_eq, hother, hmap, _, hmul⟩ :=
      exists_ordered_exceptional_positions (by omega) hx
    obtain ⟨hq, hr0, hpd0⟩ :=
      head_exceptional_of_prime_dvd hp (by omega) hpb hx hpx hr_mono hd_eq hother
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    let r' : Fin (k + 1) → ℕ := fun i ↦ r (Fin.cast hk.symm i)
    let d' : Fin (k + 1) → ℕ := fun i ↦ d (Fin.cast hk.symm i)
    have hcast0 : Fin.cast hk.symm (0 : Fin (k + 1)) = ⟨0, hq⟩ := by
      ext
      rfl
    have hr'0 : r' 0 = 0 := by
      dsimp only [r']
      rw [hcast0]
      exact hr0
    have hpd'0 : p ∣ d' 0 := by
      dsimp only [d']
      rw [hcast0]
      exact hpd0
    have hd'0_ge : 2 ≤ d' 0 := (hd_bounds (Fin.cast hk.symm 0)).1
    have hr'_mono : StrictMono r' := fun i j hij ↦ hr_mono hij
    have hr'_lt : ∀ i, r' i < (Nat.digits b x).length := fun i ↦ hr_lt _
    have hmap' : Finset.univ.val.map d' = exceptionalMultiset b ν := by
      rw [fin_univ_val_map_cast hk.symm d, hmap]
    have hd'0_mem : d' 0 ∈ exceptionalMultiset b ν := by
      rw [← hmap']
      exact Multiset.mem_map_of_mem d' (Finset.mem_univ (0 : Fin (k + 1)))
    let t_tail : Fin k → ℕ := fun i ↦ r' i.succ
    let d_tail : Fin k → ℕ := fun i ↦ d' i.succ
    have ht_mono : StrictMono t_tail := fun i j hij ↦ hr'_mono (Fin.succ_lt_succ_iff.mpr hij)
    have ht_pos : ∀ i, 0 < t_tail i := fun i ↦ by
      rw [← hr'0]
      exact hr'_mono (Fin.succ_pos i)
    have hL_pos : 0 < (Nat.digits b x).length := by
      rw [← hr'0]
      exact hr'_lt 0
    have ht_lt : ∀ i, t_tail i < (Nat.digits b x).length := fun i ↦ hr'_lt i.succ
    have hmap_tail : Finset.univ.val.map d_tail = (exceptionalMultiset b ν).erase (d' 0) := by
      rw [← hmap', fin_univ_val_map_erase]
    have hsum_cast :
        ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i =
          ∑ i : Fin (k + 1), (b - 1) * (d' i - 1) * b ^ r' i :=
      (sum_cast_fin hk.symm (fun i ↦ (b - 1) * (d i - 1) * b ^ r i)).symm
    have hscaled :
        (b - 1) * x =
          initialPartialSum b (d' 0) +
            (∑ i : Fin k, (b - 1) * (d_tail i - 1) * b ^ t_tail i) +
            b ^ (Nat.digits b x).length := by
      rw [hmul, hsum_cast, Fin.sum_univ_succ, hr'0]
      exact initialPartialSum_add_sum_add_pow hb hd'0_ge
    rw [← padicValNat_mul_base_sub_one hp (by omega) hpb hx_pos.ne', hscaled]
    exact le_trans
      (padicValNat_le_exactValSearch hp (by omega) hpb
        (initialPartialSum_pos hb hd'0_ge) ht_mono ht_pos hL_pos ht_lt hmap_tail)
      (exactValSearch_le_exactMaxVal hd'0_mem hpd'0)
  · rw [padicValNat_eq_zero_of_not_dvd hpx]
    exact Nat.zero_le _

/-! ### 4. State-Level Attainment and Global Attainment -/

private lemma exists_positions_stabilizing {p b n : ℕ} {M : Multiset ℕ} {a T : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) (hT : 0 < T) (hn : M.card = n) :
    ∃ (t d : Fin n → ℕ) (L : ℕ),
      StrictMono t ∧
      (∀ i, a < t i) ∧
      a < L ∧
      (∀ i, t i < L) ∧
      Finset.univ.val.map d = M ∧
      padicValNat p (T + (∑ i : Fin n, (b - 1) * (d i - 1) * b ^ t i) + b ^ L) =
        padicValNat p T := by
  let t₀ : ℕ := max a (padicValNat p T) + 1
  let t : Fin n → ℕ := fun i ↦ t₀ + i.1
  let L : ℕ := t₀ + n
  have hlen : M.toList.length = n := by rw [Multiset.length_toList, hn]
  let d : Fin n → ℕ := fun i ↦ M.toList[i.1]'(hlen.symm ▸ i.2)
  have ht_mono : StrictMono t := fun i j hij ↦ by
    dsimp only [t]
    exact Nat.add_lt_add_left hij t₀
  have ht_gt : ∀ i, a < t i := fun i ↦ by
    dsimp only [t, t₀]
    omega
  have haL : a < L := by
    dsimp only [L, t₀]
    omega
  have htL : ∀ i, t i < L := fun i ↦ by
    dsimp only [t, L]
    exact Nat.add_lt_add_left i.2 t₀
  have hmap : Finset.univ.val.map d = M := by
    rw [fin_univ_val_map_eq_ofFn]
    have hofFn : List.ofFn d = M.toList := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
      simp [d]
    rw [hofFn, Multiset.coe_toList]
  have hfact := sum_add_pow_eq_mul_pow (b := b) (s := t₀) (L := L) (t := t) (d := d)
    (fun i ↦ Nat.le_add_right t₀ i.1) (Nat.le_add_right t₀ n)
  let C : ℕ := (∑ i : Fin n, (b - 1) * (d i - 1) * b ^ (t i - t₀)) + b ^ (L - t₀)
  have hC_pos : 0 < C := by
    have hpow_pos : 0 < b ^ (L - t₀) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    omega
  have he_pos : 0 < padicValNat p b := padicValNat_base_pos hp hb hpb
  have hgt : padicValNat p b * t₀ + padicValNat p C > padicValNat p T := by
    have h1 : t₀ ≤ padicValNat p b * t₀ := Nat.le_mul_of_pos_left t₀ he_pos
    dsimp only [t₀] at h1 ⊢
    omega
  have hval : padicValNat p (T + (∑ i : Fin n, (b - 1) * (d i - 1) * b ^ t i) + b ^ L) =
      padicValNat p T := by
    rw [add_assoc, hfact]
    exact valuation_control_nat hp hb hT hC_pos hgt
  exact ⟨t, d, L, ht_mono, ht_gt, haL, htL, hmap, hval⟩

private lemma exists_positions_padicValNat_eq_exactValSearch_aux {p b : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) :
    ∀ (n : ℕ) {M : Multiset ℕ} (a T : ℕ),
      0 < T →
      M.card = n →
      ∃ (t d : Fin n → ℕ) (L : ℕ),
        StrictMono t ∧
        (∀ i, a < t i) ∧
        a < L ∧
        (∀ i, t i < L) ∧
        Finset.univ.val.map d = M ∧
        padicValNat p (T + (∑ i : Fin n, (b - 1) * (d i - 1) * b ^ t i) + b ^ L) =
          exactValSearch p b M a T
  | 0, M, a, T, hT, hn => by
    have hM0 : M = 0 := Multiset.card_eq_zero.mp hn
    subst hM0
    let S : Finset ℕ := Finset.Ioc a (padicValNat p T / padicValNat p b)
    let f : ℕ → ℕ := fun L ↦ padicValNat p (T + b ^ L)
    by_cases hle : S.sup f ≤ padicValNat p T
    · have heq : exactValSearch p b 0 a T = padicValNat p T := by
        rw [exactValSearch_zero]
        exact max_eq_left hle
      rw [heq]
      exact exists_positions_stabilizing hp hb hpb hT rfl
    · have hlt : padicValNat p T < S.sup f := Nat.lt_of_not_ge hle
      have hS_ne : S.Nonempty := by
        by_contra hempty
        have hsup0 : S.sup f = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
        rw [hsup0] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨L, hL_mem, hL_eq⟩ := Finset.exists_mem_eq_sup S hS_ne f
      have haL : a < L := (Finset.mem_Ioc.mp hL_mem).1
      have heq : exactValSearch p b 0 a T = padicValNat p (T + b ^ L) := by
        rw [exactValSearch_zero, max_eq_right hlt.le]
        exact hL_eq
      refine ⟨Fin.elim0, Fin.elim0, L, fun i ↦ i.elim0, fun i ↦ i.elim0, haL,
        fun i ↦ i.elim0, by simp, ?_⟩
      simp [heq]
  | n + 1, M, a, T, hT, hn => by
    have hM : M ≠ 0 := by
      intro h0
      subst h0
      simp at hn
    let S : Finset ℕ := Finset.Ioc a (padicValNat p T / padicValNat p b)
    let g : ℕ → ℕ → ℕ := fun d t ↦
      exactValSearch p b (M.erase d) t (T + (b - 1) * (d - 1) * b ^ t)
    let F : ℕ → ℕ := fun d ↦ S.sup (g d)
    by_cases hle : M.toFinset.sup F ≤ padicValNat p T
    · have heq : exactValSearch p b M a T = padicValNat p T := by
        rw [exactValSearch_ne_zero hM]
        exact max_eq_left hle
      rw [heq]
      exact exists_positions_stabilizing hp hb hpb hT hn
    · have hlt : padicValNat p T < M.toFinset.sup F := Nat.lt_of_not_ge hle
      have hM_ne : M.toFinset.Nonempty := by
        by_contra hempty
        have hsup0 : M.toFinset.sup F = 0 := by
          simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
        rw [hsup0] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.exists_mem_eq_sup M.toFinset hM_ne F
      have hFd₀_gt : padicValNat p T < F d₀ := hd₀_eq ▸ hlt
      have hS_ne : S.Nonempty := by
        by_contra hempty
        have hF0 : F d₀ = 0 := by simp [F, Finset.not_nonempty_iff_eq_empty.mp hempty]
        rw [hF0] at hFd₀_gt
        exact Nat.not_lt_zero _ hFd₀_gt
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup S hS_ne (g d₀)
      have hat₀ : a < t₀ := (Finset.mem_Ioc.mp ht₀_mem).1
      have hd₀_M : d₀ ∈ M := Multiset.mem_toFinset.mp hd₀_mem
      have hcard' : (M.erase d₀).card = n := by
        rw [Multiset.card_erase_of_mem hd₀_M, hn]
        rfl
      let T' : ℕ := T + (b - 1) * (d₀ - 1) * b ^ t₀
      have hT' : 0 < T' := by omega
      obtain ⟨t_tail, d_tail, L, ht_mono, ht_gt, ht₀L, htL, hmap_tail, hval_tail⟩ :=
        exists_positions_padicValNat_eq_exactValSearch_aux hp hb hpb n t₀ T' hT' hcard'
      let t : Fin (n + 1) → ℕ := Fin.cons t₀ t_tail
      let d : Fin (n + 1) → ℕ := Fin.cons d₀ d_tail
      have ht_all_gt : ∀ i, a < t i := fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [t] using hat₀
        · simp only [t, Fin.cons_succ]
          exact lt_trans hat₀ (ht_gt j)
      have ht_all_lt : ∀ i, t i < L := fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [t] using ht₀L
        · simp only [t, Fin.cons_succ]
          exact htL j
      have hmap : Finset.univ.val.map d = M := by
        rw [fin_univ_val_map_cons, hmap_tail, Multiset.cons_erase hd₀_M]
      have hsum_eq :
          T + (∑ i : Fin (n + 1), (b - 1) * (d i - 1) * b ^ t i) + b ^ L =
            T' + (∑ i : Fin n, (b - 1) * (d_tail i - 1) * b ^ t_tail i) + b ^ L := by
        rw [Fin.sum_univ_succ]
        simp only [t, d, Fin.cons_zero, Fin.cons_succ, T']
        omega
      have htop_eq : exactValSearch p b M a T = exactValSearch p b (M.erase d₀) t₀ T' := by
        rw [exactValSearch_ne_zero hM, max_eq_right hlt.le]
        exact hd₀_eq.trans ht₀_eq
      refine ⟨t, d, L, strictMono_cons ht_mono ht_gt, ht_all_gt, lt_trans hat₀ ht₀L,
        ht_all_lt, hmap, ?_⟩
      rw [hsum_eq, hval_tail, ← htop_eq]

/-- State-level attainment: for every state `(M, a, T)` with `0 < T`, there exists a valid
placement of the remaining exceptional digits `M` and leading position `L` realizing
`exactValSearch p b M a T`. -/
theorem exists_positions_padicValNat_eq_exactValSearch {p b : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) (M : Multiset ℕ) (a T : ℕ) (hT : 0 < T) :
    ∃ (t d : Fin M.card → ℕ) (L : ℕ),
      StrictMono t ∧
      (∀ i, a < t i) ∧
      a < L ∧
      (∀ i, t i < L) ∧
      Finset.univ.val.map d = M ∧
      padicValNat p (T + (∑ i : Fin M.card, (b - 1) * (d i - 1) * b ^ t i) + b ^ L) =
        exactValSearch p b M a T :=
  exists_positions_padicValNat_eq_exactValSearch_aux hp hb hpb M.card a T hT rfl

/-- There exists an element `x ∈ FixedDigitFamily b ν` attaining
`padicValNat p x = exactMaxVal p b ν`. -/
theorem exists_mem_fixedDigitFamily_padicValNat_eq_exactMaxVal {p b : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (ν : ℕ → ℕ) :
    ∃ x ∈ FixedDigitFamily b ν, padicValNat p x = exactMaxVal p b ν := by
  by_cases h0 : exactMaxVal p b ν = 0
  · obtain ⟨x, hx, hmod⟩ := exists_mem_fixedDigitFamily_mod_eq_one (b := b) (by omega) ν
    have hndvd : ¬ p ∣ x := by
      intro hpx
      have hdiv : x = x % b + b * (x / b) := by rw [add_comm, Nat.div_add_mod]
      have hmul : p ∣ b * (x / b) := dvd_mul_of_dvd_left hpb _
      have h1 : p ∣ 1 := by
        rw [← hmod]
        exact (Nat.dvd_add_left hmul).mp (hdiv ▸ hpx)
      exact hp.not_dvd_one h1
    exact ⟨x, hx, by rw [padicValNat_eq_zero_of_not_dvd hndvd, h0]⟩
  · let S : Finset ℕ := (exceptionalMultiset b ν).toFinset.filter (p ∣ ·)
    let F : ℕ → ℕ := fun d ↦
      exactValSearch p b ((exceptionalMultiset b ν).erase d) 0 (initialPartialSum b d)
    have hmax_eq : exactMaxVal p b ν = S.sup F := exactMaxVal_def p b ν
    have hS_ne : S.Nonempty := by
      by_contra hempty
      apply h0
      rw [hmax_eq, Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp
    obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.exists_mem_eq_sup S hS_ne F
    have hd₀_M : d₀ ∈ exceptionalMultiset b ν :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hd₀_mem).1
    have hd₀_ge : 2 ≤ d₀ := ((mem_exceptionalMultiset_iff b ν d₀).mp hd₀_M).1
    let M' : Multiset ℕ := (exceptionalMultiset b ν).erase d₀
    have hT₀ : 0 < initialPartialSum b d₀ := initialPartialSum_pos hb hd₀_ge
    obtain ⟨t_tail, d_tail, L, ht_mono, ht_pos, hL_pos, ht_lt, hmap_tail, hval_tail⟩ :=
      exists_positions_padicValNat_eq_exactValSearch hp (by omega) hpb M' 0
        (initialPartialSum b d₀) hT₀
    have hcard_eq : M'.card + 1 = exceptionalCount b ν := by
      rw [← card_exceptionalMultiset]
      exact Multiset.card_erase_add_one hd₀_M
    let r' : Fin (M'.card + 1) → ℕ := Fin.cons 0 t_tail
    let d' : Fin (M'.card + 1) → ℕ := Fin.cons d₀ d_tail
    let r : Fin (exceptionalCount b ν) → ℕ := fun i ↦ r' (Fin.cast hcard_eq.symm i)
    let d : Fin (exceptionalCount b ν) → ℕ := fun i ↦ d' (Fin.cast hcard_eq.symm i)
    have hr'_mono : StrictMono r' := strictMono_cons ht_mono ht_pos
    have hr_inj : Function.Injective r := by
      intro i j hij
      have hcast : Fin.cast hcard_eq.symm i = Fin.cast hcard_eq.symm j :=
        hr'_mono.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    have hr_lt : ∀ i, r i < L := fun i ↦ by
      dsimp only [r]
      refine Fin.cases ?_ (fun j ↦ ?_) (Fin.cast hcard_eq.symm i)
      · simpa [r'] using hL_pos
      · simpa [r'] using ht_lt j
    have hmap : Finset.univ.val.map d = exceptionalMultiset b ν := by
      rw [fin_univ_val_map_cast hcard_eq.symm d', fin_univ_val_map_cons, hmap_tail]
      exact Multiset.cons_erase hd₀_M
    obtain ⟨x, hx, _, _, hmul⟩ :=
      exists_mem_fixedDigitFamily_of_positions (b := b) (by omega) hL_pos hr_inj hr_lt hmap
    have hx_pos : 0 < x := (mem_fixedDigitFamily_iff.mp hx).1
    have hsum_cast :
        ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i =
          ∑ i : Fin (M'.card + 1), (b - 1) * (d' i - 1) * b ^ r' i :=
      sum_cast_fin hcard_eq.symm (fun i ↦ (b - 1) * (d' i - 1) * b ^ r' i)
    have hscaled :
        (b - 1) * x =
          initialPartialSum b d₀ +
            (∑ i : Fin M'.card, (b - 1) * (d_tail i - 1) * b ^ t_tail i) +
            b ^ L := by
      rw [hmul, hsum_cast, Fin.sum_univ_succ]
      simp only [r', d', Fin.cons_zero, Fin.cons_succ]
      exact initialPartialSum_add_sum_add_pow hb hd₀_ge
    refine ⟨x, hx, ?_⟩
    rw [← padicValNat_mul_base_sub_one hp (by omega) hpb hx_pos.ne', hscaled, hval_tail, hmax_eq]
    exact hd₀_eq.symm

/-! ### 5. Main Theorem (`thm:exact-search`, Equation `eq:exact-max`) -/

/-- `exactMaxVal p b ν` is the greatest element of `{padicValNat p x | x ∈ FixedDigitFamily b ν}`.
-/
theorem isGreatest_padicValNat_exactMaxVal {p b : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (ν : ℕ → ℕ) :
    IsGreatest ((padicValNat p) '' FixedDigitFamily b ν) (exactMaxVal p b ν) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hval⟩ := exists_mem_fixedDigitFamily_padicValNat_eq_exactMaxVal hp hb hpb ν
    exact ⟨x, hx, hval⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact padicValNat_le_exactMaxVal hp hb hpb hx

/-- The supremum of `padicValNat p` over `FixedDigitFamily b ν` equals `exactMaxVal p b ν`. -/
theorem sSup_padicValNat_eq_exactMaxVal {p b : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (hpb : p ∣ b) (ν : ℕ → ℕ) :
    sSup ((padicValNat p) '' FixedDigitFamily b ν) = exactMaxVal p b ν :=
  (isGreatest_padicValNat_exactMaxVal hp hb hpb ν).csSup_eq

end Papers.arxiv_2608_27802
