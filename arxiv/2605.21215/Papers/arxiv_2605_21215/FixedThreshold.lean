module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Cardona, Adam Marton, "Revisiting
   $\mathfrak b$ and $\mathfrak d$ through Interval Structures", arXiv:2605.21215,
   https://arxiv.org/abs/2605.21215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_21215/README.md.
-/

public import «Papers».arxiv_2605_21215.Basic

/-!
# Fixed-Threshold Interval Relational Systems

This module formalizes the fixed-threshold interval relational systems $\mathbf{R}_\iota^k$ of
Cardona and Marton (`arXiv:2605.21215`, Section 1 Theorem A `\ref{mthmone}` and Section 2 up to
Corollary `\ref{a61}`), proving $\mathfrak{b}(\mathbf{R}_\forall^k) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}_\forall^k) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{R}_\exists^k) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{R}_\exists^k) = \mathfrak{b}$ for all $k \ge 1$, together with the
boundary cases $k = 0$ ($\mathfrak{b}(\mathbf{R}_\forall^0) = 1$, no dominating family for
$\mathbf{R}_\forall^0$, and $\mathbf{R}_\exists^0 \cong_T \mathbf{R}_\exists^1$).

## Main declarations

- Degenerate $k = 0$ for $\mathbf{R}_\forall^0$: `not_rRelForall_zero`,
  `rRelForall_zero_boundingNumber`, `not_exists_isRelDominating_rRelForall_zero`.
- Monotonicity (Fact `\ref{fac:bas}`): `fact_bas_forall_mono`, `fact_bas_exists_mono`,
  `fact_bas_exists_le_forall`.
- Universal fixed-threshold systems $\mathbf{R}_\forall^k$: `vojtas_rRelForall_one_tukeyLe`,
  `lemma_forall` (Lemma `\ref{lem:forall}`), `rRelForall_tukeyEquiv`,
  `exists_isRelUnbounded_rRelForall`, `exists_isRelDominating_rRelForall`.
- Existential fixed-threshold systems $\mathbf{R}_\exists^k$: `lemma_a31` (Lemma `\ref{a31}`),
  `lemma_a30` (Lemma `\ref{a30}`), `corollary_a32` (Corollary `\ref{a32}`),
  `lemma_a60` (Lemma `\ref{a60}`), `corollary_a61` (Corollary `\ref{a61}`),
  `mainTheorem_one` (Theorem `\ref{mthmone}`).

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): Vojtáš's characterization (p. 2), Theorem `\ref{mthmone}`
    (`mainTheorem_one`).
  - Section 2: Remark (p. 5), Fact `\ref{fac:bas}`, Lemma `\ref{lem:forall}`, Lemma `\ref{a31}`,
    Lemma `\ref{a30}`, Corollary `\ref{a32}`, Lemma `\ref{a60}`, Corollary `\ref{a61}`.
-/

@[expose] public section

open Filter Set
open scoped Cardinal

namespace Papers.arxiv_2605_21215

/-! ### Degenerate case $k = 0$ for $\mathbf{R}_\forall^0$ and monotonicity -/

/-- Degenerate case $k = 0$ (Section 2 Remark): no infinite set $X \in [\omega]^\omega$ can avoid
all but finitely many intervals $[f(n), f(n+1))$ of a strictly increasing function $f$. -/
theorem not_rRelForall_zero (f : StrictMonoNat) (X : InfiniteNat) :
    ¬ rRelForall 0 f X := by
  intro h
  rw [rRelForall, Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  obtain ⟨x, hxX, hxf⟩ := X.2.exists_gt (f.1 N)
  have hex : ∃ n : ℕ, x < f.1 (N + n + 1) := by
    have hid : N + x + 1 ≤ f.1 (N + x + 1) := by simpa only [id_eq] using f.2.id_le (N + x + 1)
    exact ⟨x, by omega⟩
  let d := Nat.find hex
  have hd : x < f.1 (N + d + 1) := Nat.find_spec hex
  have hge : f.1 (N + d) ≤ x := by
    rcases hd_eq : d with _ | m
    · exact hxf.le
    · have hnot : ¬ x < f.1 (N + m + 1) :=
        Nat.find_min hex (by omega : m < d)
      exact not_lt.mp hnot
  have hmem : x ∈ Set.Ico (f.1 (N + d)) (f.1 (N + d + 1)) ∩ X.1 := ⟨⟨hge, hd⟩, hxX⟩
  have hpos : 0 < (Set.Ico (f.1 (N + d)) (f.1 (N + d + 1)) ∩ X.1).ncard :=
    (Set.ncard_pos ((Set.finite_Ico _ _).inter_of_left _)).mpr ⟨x, hmem⟩
  have hle0 := hN (N + d) (Nat.le_add_right N d)
  omega

/-- For $k = 0$, $\mathfrak{b}(\mathbf{R}_\forall^0) = 1$. -/
theorem rRelForall_zero_boundingNumber :
    SetTheory.relBoundingNumber (rRelForall 0) = 1 := by
  apply le_antisymm
  · obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
    have hunb : SetTheory.IsRelUnbounded (rRelForall 0) {f₀} := by
      rintro ⟨X, hX⟩
      exact not_rRelForall_zero f₀ X (hX f₀ (Set.mem_singleton f₀))
    simpa only [Cardinal.mk_singleton] using SetTheory.relBoundingNumber_le_of_isRelUnbounded hunb
  · rw [SetTheory.le_relBoundingNumber_iff]
    · intro F hF
      obtain ⟨f, hf⟩ := hF.nonempty
      have h1 : #({f} : Set StrictMonoNat) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hf)
      simpa only [Cardinal.mk_singleton] using h1
    · obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
      exact ⟨{f₀}, by rintro ⟨X, hX⟩; exact not_rRelForall_zero f₀ X (hX f₀ rfl)⟩

/-- For $k = 0$, no dominating family exists for $\mathbf{R}_\forall^0$. -/
theorem not_exists_isRelDominating_rRelForall_zero :
    ¬ ∃ D : Set InfiniteNat, SetTheory.IsRelDominating (rRelForall 0) D := by
  rintro ⟨D, hD⟩
  obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
  obtain ⟨X, _, hrel⟩ := hD f₀
  exact not_rRelForall_zero f₀ X hrel

/-- Fact `\ref{fac:bas}`(1) for $\iota = \forall$: if $k \le \ell$, then
$\mathbf{R}_\forall^\ell \preceq_T \mathbf{R}_\forall^k$. -/
theorem fact_bas_forall_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (rRelForall l) (rRelForall k) :=
  ⟨id, id, fun _ _ h ↦ h.mono fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fac:bas}`(1) for $\iota = \exists$: if $k \le \ell$, then
$\mathbf{R}_\exists^\ell \preceq_T \mathbf{R}_\exists^k$. -/
theorem fact_bas_exists_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (rRelExists l) (rRelExists k) :=
  ⟨id, id, fun _ _ h ↦ Filter.Frequently.mono h fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fac:bas}`(2): for every $k \in \omega$, $\mathbf{R}_\exists^k \preceq_T
\mathbf{R}_\forall^k$. -/
theorem fact_bas_exists_le_forall (k : ℕ) :
    SetTheory.RelTukeyLe (rRelExists k) (rRelForall k) :=
  ⟨id, id, fun _ _ h ↦ Filter.Eventually.frequently h⟩

/-! ### Universal fixed-threshold systems $\mathbf{R}_\forall^k$ -/

private def spareOneStepSeq (g : StrictMonoNat) : ℕ → ℕ
  | 0 => g.1 0
  | n + 1 => g.1 (spareOneStepSeq g n) + 1

private theorem strictMono_spareOneStepSeq (g : StrictMonoNat) :
    StrictMono (spareOneStepSeq g) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [spareOneStepSeq]
    exact Nat.lt_succ_of_le (g.2.id_le (spareOneStepSeq g n))

/-- Vojtáš's reduction $\mathbf{R}_\forall^1 \preceq_T \mathbf{D}$ (Vojtáš 1998). -/
theorem vojtas_rRelForall_one_tukeyLe :
    SetTheory.RelTukeyLe (rRelForall 1) SetTheory.eventuallyLeStrictMono := by
  let ψMinus : StrictMonoNat → StrictMonoNat :=
    fun f ↦ ⟨fun n ↦ f.1 (n + 1), f.2.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)⟩
  let ψPlus : StrictMonoNat → InfiniteNat :=
    fun g ↦ ⟨Set.range (spareOneStepSeq g),
      Set.infinite_range_of_injective (strictMono_spareOneStepSeq g).injective⟩
  refine ⟨ψMinus, ψPlus, fun f g hle ↦ ?_⟩
  rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop] at hle
  obtain ⟨N₀, hN₀⟩ := hle
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₀ ≤ spareOneStepSeq g N₁ :=
    ⟨N₀, (strictMono_spareOneStepSeq g).id_le N₀⟩
  rw [rRelForall, Filter.eventually_atTop]
  refine ⟨spareOneStepSeq g N₁ + 2, fun n hn ↦ ?_⟩
  refine (Set.ncard_le_one ((Set.finite_Ico _ _).inter_of_left _)).mpr ?_
  rintro x ⟨hx_ico, j, rfl⟩ y ⟨hy_ico, m, rfl⟩
  suffices hjm : j = m by subst hjm; rfl
  by_contra hne
  have hlt_case : ∀ a b : ℕ,
      spareOneStepSeq g a ∈ Set.Ico (f.1 n) (f.1 (n + 1)) →
      spareOneStepSeq g b ∈ Set.Ico (f.1 n) (f.1 (n + 1)) → a < b → False := by
    intro a b ha hb hab
    simp only [Set.mem_Ico] at ha hb
    have ha_gt : N₁ < a := by
      rw [← (strictMono_spareOneStepSeq g).lt_iff_lt]
      have hfn : n ≤ f.1 n := by simpa only [id_eq] using f.2.id_le n
      omega
    have ha_ge : N₀ ≤ spareOneStepSeq g a :=
      le_trans hN₁ ((strictMono_spareOneStepSeq g).monotone ha_gt.le)
    have h1 : n + 1 ≤ spareOneStepSeq g a + 1 := by
      have hfn : n ≤ f.1 n := by simpa only [id_eq] using f.2.id_le n
      omega
    have h2 : f.1 (n + 1) ≤ f.1 (spareOneStepSeq g a + 1) := f.2.monotone h1
    have h3 : f.1 (spareOneStepSeq g a + 1) < spareOneStepSeq g (a + 1) := by
      have hle' := hN₀ (spareOneStepSeq g a) ha_ge
      simp only [ψMinus, spareOneStepSeq] at hle' ⊢
      omega
    have h4 : spareOneStepSeq g (a + 1) ≤ spareOneStepSeq g b :=
      (strictMono_spareOneStepSeq g).monotone hab
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact False.elim (hlt_case j m hx_ico hy_ico hlt)
  · exact False.elim (hlt_case m j hy_ico hx_ico hgt)

/-- Lemma `\ref{lem:forall}`: for every $k \ge 1$ (in particular $k \ge 2$),
$\mathbf{D} \preceq_T \mathbf{R}_\forall^k$. -/
theorem lemma_forall {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyLe SetTheory.eventuallyLeStrictMono (rRelForall k) := by
  let ψPlus : InfiniteNat → StrictMonoNat :=
    fun X ↦ ⟨fun n ↦ enumInf X ((k + 1) * n),
      (strictMono_enumInf X).comp (fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab (by omega))⟩
  refine ⟨id, ψPlus, fun f X hrel ↦ ?_⟩
  rw [rRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  have hstep : ∀ d : ℕ, countLt X (f.1 (N + d)) ≤ countLt X (f.1 N) + k * d := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      have heq : N + (m + 1) = N + m + 1 := by omega
      rw [heq]
      have hadd := countLt_add_ico_ncard X (f.2.monotone (by omega : N + m ≤ N + m + 1))
      have hico := hN (N + m) (Nat.le_add_right N m)
      dsimp only [id_eq] at hico
      have hmul : k * (m + 1) = k * m + k := Nat.mul_succ k m
      omega
  rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop]
  refine ⟨max N (countLt X (f.1 N) + 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnc : countLt X (f.1 N) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : countLt X (f.1 n) ≤ countLt X (f.1 N) + k * (n - N) := by
    have heq : N + (n - N) = n := Nat.add_sub_of_le hnN
    simpa only [heq] using hstep (n - N)
  have h2 : countLt X (f.1 n) ≤ (k + 1) * n := by
    have hkn : k * (n - N) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n N)
    nlinarith
  exact (countLt_le_iff_le_enumInf X).mp h2

/-- Tukey equivalence $\mathbf{R}_\forall^k \cong_T \mathbf{D}$ for every $k \ge 1$. -/
theorem rRelForall_tukeyEquiv {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (rRelForall k) SetTheory.eventuallyLeStrictMono :=
  ⟨(fact_bas_forall_mono hk).trans vojtas_rRelForall_one_tukeyLe, lemma_forall hk⟩

/-- `rRelForall k` admits an unbounded set for every $k \ge 1$. -/
theorem exists_isRelUnbounded_rRelForall {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Set StrictMonoNat, SetTheory.IsRelUnbounded (rRelForall k) F := by
  obtain ⟨ψMinus, _, hconn⟩ := (rRelForall_tukeyEquiv hk).2
  obtain ⟨F, hF⟩ := SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

/-- `rRelForall k` admits a dominating set for every $k \ge 1$. -/
theorem exists_isRelDominating_rRelForall {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating (rRelForall k) D := by
  obtain ⟨_, ψPlus, hconn⟩ := (rRelForall_tukeyEquiv hk).1
  obtain ⟨D, hD⟩ := SetTheory.exists_isRelDominating_eventuallyLeStrictMono
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-! ### Existential fixed-threshold systems $\mathbf{R}_\exists^k$ -/

/-- Lemma `\ref{a31}`: $\mathbf{R}_\exists^1 \preceq_T \mathbf{D}^\perp$. -/
theorem lemma_a31 :
    SetTheory.RelTukeyLe (rRelExists 1) (SetTheory.relDual SetTheory.eventuallyLeStrictMono) := by
  let ψPlus : StrictMonoNat → InfiniteNat :=
    fun b ↦ ⟨Set.range b.1, Set.infinite_range_of_injective b.2.injective⟩
  refine ⟨id, ψPlus, fun f b hnot ↦ ?_⟩
  rw [SetTheory.relDual_iff, SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop] at hnot
  by_contra hrel
  rw [rRelExists, Filter.not_frequently, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  have hex : ∀ n : ℕ, N ≤ n → ∃ j : ℕ, b.1 j ∈ Set.Ico (f.1 n) (f.1 (n + 1)) := by
    intro n hn
    have hgt : 1 < (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ (ψPlus b).1).ncard := not_le.mp (hN n hn)
    obtain ⟨x, hx⟩ := (Set.ncard_pos ((Set.finite_Ico _ _).inter_of_left _)).mp
      (Nat.zero_lt_of_lt hgt)
    rcases hx with ⟨hx_ico, j, rfl⟩
    exact ⟨j, hx_ico⟩
  let s : ℕ → ℕ := fun n ↦ if hn : N ≤ n then Nat.find (hex n hn) else 0
  have hs_spec : ∀ n : ℕ, N ≤ n → b.1 (s n) ∈ Set.Ico (f.1 n) (f.1 (n + 1)) := by
    intro n hn
    simp only [s, hn, ↓reduceDIte]
    exact Nat.find_spec (hex n hn)
  have hs_min : ∀ n : ℕ, N ≤ n → ∀ j : ℕ, j < s n → b.1 j < f.1 n := by
    intro n hn j hj
    have hj' : j < Nat.find (hex n hn) := by
      simpa only [s, hn, ↓reduceDIte] using hj
    have hnot_mem : b.1 j ∉ Set.Ico (f.1 n) (f.1 (n + 1)) := Nat.find_min (hex n hn) hj'
    have hsn := hs_spec n hn
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hnot_mem hsn
    rcases hnot_mem with hlt | hge
    · exact hlt
    · exfalso
      have hbj_lt : b.1 j < b.1 (s n) := b.2 hj
      omega
  have hs_step : ∀ n : ℕ, N ≤ n → s n + 2 ≤ s (n + 1) := by
    intro n hn
    have hgt : 1 < (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ (ψPlus b).1).ncard := not_le.mp (hN n hn)
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (Set.one_lt_ncard ((Set.finite_Ico _ _).inter_of_left _)).mp hgt
    rcases hx with ⟨hx_ico, j₁, rfl⟩
    rcases hy with ⟨hy_ico, j₂, rfl⟩
    have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h ↦ hxy (congrArg b.1 h)
    have hlt_case : ∀ a c : ℕ,
        b.1 a ∈ Set.Ico (f.1 n) (f.1 (n + 1)) →
        b.1 c ∈ Set.Ico (f.1 n) (f.1 (n + 1)) → a < c → s n + 2 ≤ s (n + 1) := by
      intro a c ha hc hac
      have hsn_le_a : s n ≤ a := by
        simp only [s, hn, ↓reduceDIte]
        exact Nat.find_min' (hex n hn) ha
      have hsn1 := hs_spec (n + 1) (by omega)
      simp only [Set.mem_Ico] at hc hsn1
      have hlt_sn1 : c < s (n + 1) := by
        rw [← b.2.lt_iff_lt]
        omega
      omega
    rcases lt_or_gt_of_ne hj₁_ne_j₂ with hlt | hgt'
    · exact hlt_case j₁ j₂ hx_ico hy_ico hlt
    · exact hlt_case j₂ j₁ hy_ico hx_ico hgt'
  have hs_lin : ∀ d : ℕ, s N + 2 * d ≤ s (N + d) := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      have hst := hs_step (N + m) (Nat.le_add_right N m)
      have heq : N + (m + 1) = N + m + 1 := by omega
      rw [heq]
      omega
  apply hnot
  refine ⟨2 * N + 1, fun n hn ↦ ?_⟩
  have hn_lt_sn : n < s n := by
    have heq : N + (n - N) = n := Nat.add_sub_of_le (by omega)
    have hlin := hs_lin (n - N)
    rw [heq] at hlin
    omega
  exact (hs_min n (by omega) n hn_lt_sn).le

/-- Lemma `\ref{a30}`: for every $k \ge 1$, $\mathbb{I}^\perp \preceq_T \mathbf{R}_\exists^k$. -/
theorem lemma_a30 {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyLe (SetTheory.relDual blassInclusionRel) (rRelExists k) := by
  let ψPlus : InfiniteNat → StrictMonoNat :=
    fun X ↦ ⟨fun n ↦ enumInf X (n * (k + 1)),
      (strictMono_enumInf X).comp (fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab (by omega))⟩
  refine ⟨id, ψPlus, fun g X hrel ↦ ?_⟩
  rw [SetTheory.relDual_iff, blassInclusionRel, Filter.eventually_atTop]
  rintro ⟨N, hN⟩
  rw [rRelExists, Filter.frequently_atTop] at hrel
  obtain ⟨n, hnN, hn_card⟩ := hrel N
  dsimp only [id_eq] at hn_card
  obtain ⟨m, hm⟩ := hN n hnN
  have hsub : Set.Ico (enumInf X (m * (k + 1))) (enumInf X (m * (k + 1) + (k + 1))) ∩ X.1 ⊆
      Set.Ico (g.1 n) (g.1 (n + 1)) ∩ X.1 := by
    intro x ⟨hx_ico, hxX⟩
    have hm' : Set.Ico (enumInf X (m * (k + 1))) (enumInf X (m * (k + 1) + (k + 1))) ⊆
        Set.Ico (g.1 n) (g.1 (n + 1)) := by
      simpa only [ψPlus, Nat.add_mul, Nat.one_mul] using hm
    exact ⟨hm' hx_ico, hxX⟩
  have hge : k + 1 ≤ (Set.Ico (g.1 n) (g.1 (n + 1)) ∩ X.1).ncard :=
    (ico_inter_ncard_ge_of_enumInf X (m * (k + 1)) (k + 1)).trans
      (Set.ncard_le_ncard hsub ((Set.finite_Ico _ _).inter_of_left _))
  omega

/-- Lemma `\ref{a60}`: $\mathbf{R}_\exists^0 \preceq_T \mathbf{R}_\exists^1$. -/
theorem lemma_a60 :
    SetTheory.RelTukeyLe (rRelExists 0) (rRelExists 1) := by
  let ψMinus : StrictMonoNat → StrictMonoNat :=
    fun f ↦ ⟨fun n ↦ f.1 (2 * n), strictMono_nat_of_lt_succ fun n ↦ f.2 (by omega)⟩
  refine ⟨ψMinus, id, fun f X hrel ↦ ?_⟩
  rw [rRelExists, Filter.frequently_atTop] at hrel ⊢
  intro N
  obtain ⟨n, hnN, hn_card⟩ := hrel N
  have hdisj : Disjoint (Set.Ico (f.1 (2 * n)) (f.1 (2 * n + 1)) ∩ X.1)
      (Set.Ico (f.1 (2 * n + 1)) (f.1 (2 * n + 2)) ∩ X.1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2
    omega
  have hunion : (Set.Ico (f.1 (2 * n)) (f.1 (2 * n + 1)) ∩ X.1) ∪
      (Set.Ico (f.1 (2 * n + 1)) (f.1 (2 * n + 2)) ∩ X.1) =
      Set.Ico (f.1 (2 * n)) (f.1 (2 * (n + 1))) ∩ X.1 := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    have hlt1 : f.1 (2 * n) ≤ f.1 (2 * n + 1) := f.2.monotone (by omega)
    have heq2 : f.1 (2 * n + 2) = f.1 (2 * (n + 1)) := congrArg f.1 (by omega)
    rw [heq2]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨_, h2⟩, h3⟩)
      · exact ⟨⟨h1, lt_of_lt_of_le h2 (f.2.monotone (by omega))⟩, h3⟩
      · exact ⟨⟨le_trans hlt1 ‹_›, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x < f.1 (2 * n + 1)
      · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
      · exact Or.inr ⟨⟨not_lt.mp hx, h2⟩, h3⟩
  have hsum : (Set.Ico (f.1 (2 * n)) (f.1 (2 * n + 1)) ∩ X.1).ncard +
      (Set.Ico (f.1 (2 * n + 1)) (f.1 (2 * n + 2)) ∩ X.1).ncard ≤ 1 := by
    rw [← Set.ncard_union_eq hdisj, hunion]
    exact hn_card
  have heq_step : 2 * n + 1 + 1 = 2 * n + 2 := by omega
  by_cases h0 : (Set.Ico (f.1 (2 * n)) (f.1 (2 * n + 1)) ∩ X.1).ncard = 0
  · exact ⟨2 * n, by omega, h0.le⟩
  · refine ⟨2 * n + 1, by omega, ?_⟩
    dsimp only [id_eq]
    rw [heq_step]
    omega

/-- `rRelExists k` admits an unbounded set for every $k \ge 0$. -/
theorem exists_isRelUnbounded_rRelExists (k : ℕ) :
    ∃ F : Set StrictMonoNat, SetTheory.IsRelUnbounded (rRelExists k) F := by
  obtain ⟨ψMinus, _, hconn⟩ := lemma_a30 (k := k + 1) (by omega)
  have hunb : ∃ F : Set StrictMonoNat,
      SetTheory.IsRelUnbounded (SetTheory.relDual blassInclusionRel) F := by
    simp only [SetTheory.isRelUnbounded_relDual_iff]
    exact exists_isRelDominating_blassInclusionRel
  obtain ⟨F, hF⟩ := hunb
  obtain ⟨ψMinus', _, hconn'⟩ := fact_bas_exists_mono (Nat.le_succ k)
  exact ⟨ψMinus' '' (ψMinus '' F), hconn'.image_isRelUnbounded (hconn.image_isRelUnbounded hF)⟩

/-- `rRelExists k` admits a dominating set for every $k \ge 0$. -/
theorem exists_isRelDominating_rRelExists (k : ℕ) :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating (rRelExists k) D := by
  have hle : SetTheory.RelTukeyLe (rRelExists k) (rRelForall (max k 1)) := by
    cases k with
    | zero => exact SetTheory.RelTukeyLe.trans lemma_a60 (fact_bas_exists_le_forall 1)
    | succ m =>
      simpa only [Nat.max_eq_left (Nat.succ_pos m)] using fact_bas_exists_le_forall (m + 1)
  obtain ⟨_, ψPlus, hconn⟩ := hle
  obtain ⟨D, hD⟩ := exists_isRelDominating_rRelForall (k := max k 1) (le_max_right k 1)
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-- Corollary `\ref{a32}`: for any $k \ge 1$, $\mathfrak{d}(\mathbf{R}_\exists^k) = \mathfrak{b}$
and $\mathfrak{b}(\mathbf{R}_\exists^k) = \mathfrak{d}$. -/
theorem corollary_a32 {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.relDominatingNumber (rRelExists k) = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber (rRelExists k) = Cardinal.dominatingNumber := by
  have hdom_le : SetTheory.relDominatingNumber (rRelExists k) ≤ Cardinal.boundingNumber := by
    have hdom_dual : ∃ D : Set StrictMonoNat,
        SetTheory.IsRelDominating (SetTheory.relDual SetTheory.eventuallyLeStrictMono) D := by
      simp only [SetTheory.isRelDominating_relDual_iff]
      exact SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono
    have h1 := ((fact_bas_exists_mono hk).trans lemma_a31).relDominatingNumber_le hdom_dual
    simpa only [SetTheory.relDominatingNumber_relDual,
      SetTheory.relBoundingNumber_eventuallyLeStrictMono] using h1
  have hdom_ge : Cardinal.boundingNumber ≤ SetTheory.relDominatingNumber (rRelExists k) := by
    have h1 := (lemma_a30 hk).relDominatingNumber_le (exists_isRelDominating_rRelExists k)
    simpa only [SetTheory.relDominatingNumber_relDual, blassInclusionRel_boundingNumber] using h1
  have hbdd_ge : Cardinal.dominatingNumber ≤ SetTheory.relBoundingNumber (rRelExists k) := by
    have h1 := ((fact_bas_exists_mono hk).trans lemma_a31).relBoundingNumber_le
      (exists_isRelUnbounded_rRelExists k)
    simpa only [SetTheory.relBoundingNumber_relDual,
      SetTheory.relDominatingNumber_eventuallyLeStrictMono] using h1
  have hbdd_le : SetTheory.relBoundingNumber (rRelExists k) ≤ Cardinal.dominatingNumber := by
    have hunb : ∃ F : Set StrictMonoNat,
        SetTheory.IsRelUnbounded (SetTheory.relDual blassInclusionRel) F := by
      simp only [SetTheory.isRelUnbounded_relDual_iff]
      exact exists_isRelDominating_blassInclusionRel
    have h1 := (lemma_a30 hk).relBoundingNumber_le hunb
    simpa only [SetTheory.relBoundingNumber_relDual, blassInclusionRel_dominatingNumber] using h1
  exact ⟨le_antisymm hdom_le hdom_ge, le_antisymm hbdd_le hbdd_ge⟩

/-- Corollary `\ref{a61}`: $\mathfrak{d}(\mathbf{R}_\exists^0) = \mathfrak{b}$ and
$\mathfrak{b}(\mathbf{R}_\exists^0) = \mathfrak{d}$. -/
theorem corollary_a61 :
    SetTheory.relDominatingNumber (rRelExists 0) = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber (rRelExists 0) = Cardinal.dominatingNumber := by
  have h1 := corollary_a32 (k := 1) le_rfl
  have hle : SetTheory.RelTukeyLe (rRelExists 0) (rRelExists 1) := lemma_a60
  have hge : SetTheory.RelTukeyLe (rRelExists 1) (rRelExists 0) :=
    fact_bas_exists_mono (Nat.zero_le 1)
  have heq : SetTheory.RelTukeyEquiv (rRelExists 0) (rRelExists 1) := ⟨hle, hge⟩
  exact ⟨(heq.relDominatingNumber_eq (exists_isRelDominating_rRelExists 0)
      (exists_isRelDominating_rRelExists 1)).trans h1.1,
    (heq.relBoundingNumber_eq (exists_isRelUnbounded_rRelExists 0)
      (exists_isRelUnbounded_rRelExists 1)).trans h1.2⟩

/-- Theorem `\ref{mthmone}`: for every $k \ge 1$,
$\mathfrak{b}(\mathbf{R}_\forall^k) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}_\forall^k) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{R}_\exists^k) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{R}_\exists^k) = \mathfrak{b}$. -/
theorem mainTheorem_one {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.relBoundingNumber (rRelForall k) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (rRelForall k) = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber (rRelExists k) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (rRelExists k) = Cardinal.boundingNumber := by
  have hforall := rRelForall_tukeyEquiv hk
  have hexists := corollary_a32 hk
  exact ⟨(hforall.relBoundingNumber_eq (exists_isRelUnbounded_rRelForall hk)
      SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono).trans
      SetTheory.relBoundingNumber_eventuallyLeStrictMono,
    (hforall.relDominatingNumber_eq (exists_isRelDominating_rRelForall hk)
      SetTheory.exists_isRelDominating_eventuallyLeStrictMono).trans
      SetTheory.relDominatingNumber_eventuallyLeStrictMono,
    hexists.2, hexists.1⟩

end Papers.arxiv_2605_21215
