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

public import «Papers».arxiv_2605_21215.FixedThreshold

/-!
# Colored (Partition) Interval Relational Systems

This module formalizes the colored / partition interval relational systems
$\mathbf{R}_\iota^{\mathrm{col}, k}$ of Cardona and Marton (`arXiv:2605.21215`, Section 1
Theorem B `\ref{mthmthird}` and Section 2 up to Corollary `\ref{a66}`), proving
$\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, 1}) = 2$ and, for every $k \ge 2$,
$\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, k}) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}_\forall^{\mathrm{col}, k}) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{R}_\exists^{\mathrm{col}, k}) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{R}_\exists^{\mathrm{col}, k}) = \mathfrak{b}$.

## Main declarations

- Degenerate $k = 1$: `remark_col_one` ($\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, 1}) = 2$).
- Monotonicity (Fact `\ref{fct:partbd}`): `fact_partbd_forall_mono`, `fact_partbd_exists_mono`,
  `fact_partbd_exists_le_forall`.
- Universal colored systems: `lemma1_partbd` (Lemma `\ref{lem1:partbd}`),
  `lemma2_partbd_forall` (Lemma `\ref{lem2:partbd}` for $\forall$),
  `corollary_a65` (Corollary `\ref{a65}`).
- Existential colored systems: `fact_Nintervals` (Fact `\ref{Nintervals}`),
  `lemma2_partbd_exists` (Lemma `\ref{lem2:partbd}` for $\exists$),
  `lemma3_partbd` (Lemma `\ref{lem3:partbd}`), `corollary_a66` (Corollary `\ref{a66}`),
  `mainTheorem_third` (Theorem `\ref{mthmthird}`).

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): Theorem `\ref{mthmthird}` (`mainTheorem_third`).
  - Section 2: Remark (p. 7), Fact `\ref{fct:partbd}`, Lemma `\ref{lem1:partbd}`,
    Lemma `\ref{lem2:partbd}`, Corollary `\ref{a65}`, Fact `\ref{Nintervals}`,
    Lemma `\ref{lem3:partbd}`, Corollary `\ref{a66}`.
-/

@[expose] public section

open Filter Set
open scoped Cardinal

namespace Papers.arxiv_2605_21215

private theorem finite_blocks_meeting_Ico (P : FinNatPartition) (a b : ℕ) :
    {B ∈ P.1 | (Set.Ico a b ∩ B).Nonempty}.Finite := by
  have huniv : ∀ x : ℕ, ∃ B ∈ P.1, x ∈ B := by
    intro x
    have hx : x ∈ ⋃₀ P.1 := by rw [P.2.2.2.2]; exact Set.mem_univ x
    exact Set.mem_sUnion.mp hx
  refine Set.Finite.subset
    (Set.Finite.image (fun x : ℕ ↦ Classical.choose (huniv x)) (Set.finite_Ico a b)) ?_
  rintro B ⟨hBP, x, hxI, hxB⟩
  refine ⟨x, hxI, ?_⟩
  have hspec := Classical.choose_spec (huniv x)
  by_contra hne
  exact Set.disjoint_left.mp (P.2.2.2.1 hspec.1 hBP hne) hspec.2 hxB

private theorem mk_pair_eq_two {α : Type*} {a b : α} (hab : a ≠ b) :
    (#({a, b} : Set α)) = 2 := by
  rw [Set.insert_eq, Cardinal.mk_union_of_disjoint (Set.disjoint_singleton.mpr hab),
    Cardinal.mk_singleton, Cardinal.mk_singleton]
  norm_num

/-- Degenerate case $k = 1$ (Section 2 Remark): $\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col},
1}) = 2$. -/
theorem remark_col_one :
    SetTheory.relBoundingNumber (rColRelForall 1) = 2 := by
  let f : StrictMonoNat := ⟨fun n ↦ 2 * n, strictMono_nat_of_lt_succ fun n ↦ by omega⟩
  let g : StrictMonoNat := ⟨fun n ↦ 2 * n + 1, strictMono_nat_of_lt_succ fun n ↦ by omega⟩
  have hfg : f ≠ g := fun h ↦ by
    have h0 : f.1 0 = g.1 0 := congrFun (congrArg Subtype.val h) 0
    simp [f, g] at h0
  have hunb2 : SetTheory.IsRelUnbounded (rColRelForall 1) ({f, g} : Set StrictMonoNat) := by
    rintro ⟨P, hP⟩
    have hf := hP f (by simp)
    have hg := hP g (by simp)
    rw [rColRelForall, Filter.eventually_atTop] at hf hg
    obtain ⟨N₁, hN₁⟩ := hf
    obtain ⟨N₂, hN₂⟩ := hg
    let N := max N₁ N₂
    have hsub_single : ∀ n : ℕ, N ≤ n →
        ∃ B ∈ P.1, Set.Ico (f.1 n) (f.1 (n + 1)) ⊆ B ∧ Set.Ico (g.1 n) (g.1 (n + 1)) ⊆ B := by
      intro n hn
      have hf1 := hN₁ n (le_trans (le_max_left _ _) hn)
      have hg1 := hN₂ n (le_trans (le_max_right _ _) hn)
      have hfin_f := finite_blocks_meeting_Ico P (f.1 n) (f.1 (n + 1))
      have hfin_g := finite_blocks_meeting_Ico P (g.1 n) (g.1 (n + 1))
      have huniv : ∀ x : ℕ, ∃ B ∈ P.1, x ∈ B := by
        intro x
        have hx : x ∈ ⋃₀ P.1 := by rw [P.2.2.2.2]; exact Set.mem_univ x
        exact Set.mem_sUnion.mp hx
      obtain ⟨Bf, hBfP, hfnBf⟩ := huniv (f.1 n)
      have hBf_mem : Bf ∈ {B ∈ P.1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty} :=
        ⟨hBfP, f.1 n, ⟨le_rfl, f.2 (Nat.lt_succ_self n)⟩, hfnBf⟩
      obtain ⟨Bg, hBgP, hgnBg⟩ := huniv (g.1 n)
      have hBg_mem : Bg ∈ {B ∈ P.1 | (Set.Ico (g.1 n) (g.1 (n + 1)) ∩ B).Nonempty} :=
        ⟨hBgP, g.1 n, ⟨le_rfl, g.2 (Nat.lt_succ_self n)⟩, hgnBg⟩
      have hBf_sub : Set.Ico (f.1 n) (f.1 (n + 1)) ⊆ Bf := by
        intro x hxI
        obtain ⟨B', hB'P, hxB'⟩ := huniv x
        have heq := (Set.ncard_le_one hfin_f).mp hf1 B' ⟨hB'P, x, hxI, hxB'⟩ Bf hBf_mem
        exact heq ▸ hxB'
      have hBg_sub : Set.Ico (g.1 n) (g.1 (n + 1)) ⊆ Bg := by
        intro x hxI
        obtain ⟨B', hB'P, hxB'⟩ := huniv x
        have heq := (Set.ncard_le_one hfin_g).mp hg1 B' ⟨hB'P, x, hxI, hxB'⟩ Bg hBg_mem
        exact heq ▸ hxB'
      have hBf_eq_Bg : Bf = Bg := by
        have hgn_f : g.1 n ∈ Set.Ico (f.1 n) (f.1 (n + 1)) := by
          simp [f, g]; omega
        have hgn_g : g.1 n ∈ Set.Ico (g.1 n) (g.1 (n + 1)) :=
          ⟨le_rfl, g.2 (Nat.lt_succ_self n)⟩
        by_contra hne
        exact Set.disjoint_left.mp (P.2.2.2.1 hBfP hBgP hne) (hBf_sub hgn_f) (hBg_sub hgn_g)
      exact ⟨Bf, hBfP, hBf_sub, hBf_eq_Bg ▸ hBg_sub⟩
    obtain ⟨B₀, hB₀P, hB₀_sub, _⟩ := hsub_single N le_rfl
    have hall_sub : ∀ d : ℕ, Set.Ico (f.1 (N + d)) (f.1 (N + d + 1)) ⊆ B₀ := by
      intro d
      induction d with
      | zero => simpa using hB₀_sub
      | succ m ih =>
        obtain ⟨Bm, hBmP, hBm_f, hBm_g⟩ := hsub_single (N + m) (Nat.le_add_right N m)
        obtain ⟨Bm1, hBm1P, hBm1_f, _⟩ := hsub_single (N + (m + 1)) (by omega)
        have hBm_eq_B₀ : Bm = B₀ := by
          have hmem : f.1 (N + m) ∈ Set.Ico (f.1 (N + m)) (f.1 (N + m + 1)) :=
            ⟨le_rfl, f.2 (Nat.lt_succ_self _)⟩
          by_contra hne
          exact Set.disjoint_left.mp (P.2.2.2.1 hBmP hB₀P hne) (hBm_f hmem) (ih hmem)
        have hBm1_eq_Bm : Bm1 = Bm := by
          have hpt : f.1 (N + (m + 1)) ∈ Set.Ico (g.1 (N + m)) (g.1 (N + m + 1)) := by
            simp [f, g]; omega
          have hpt2 : f.1 (N + (m + 1)) ∈ Set.Ico (f.1 (N + (m + 1))) (f.1 (N + (m + 1) + 1)) :=
            ⟨le_rfl, f.2 (Nat.lt_succ_self _)⟩
          by_contra hne
          exact Set.disjoint_left.mp (P.2.2.2.1 hBm1P hBmP hne) (hBm1_f hpt2) (hBm_g hpt)
        simpa only [hBm1_eq_Bm, hBm_eq_B₀] using hBm1_f
    have hinf_sub : Set.Ici (f.1 N) ⊆ B₀ := by
      intro x hx
      simp only [f, Set.mem_Ici] at hx
      have hd : N ≤ x / 2 := by omega
      have hx_mem : x ∈ Set.Ico (f.1 (N + (x / 2 - N))) (f.1 (N + (x / 2 - N) + 1)) := by
        rw [Nat.add_sub_of_le hd]
        simp only [f, Set.mem_Ico]
        omega
      exact hall_sub (x / 2 - N) hx_mem
    exact (Set.Ici_infinite (f.1 N)).mono hinf_sub (P.2.2.1 B₀ hB₀P).2
  apply le_antisymm
  · exact mk_pair_eq_two hfg ▸ SetTheory.relBoundingNumber_le_of_isRelUnbounded hunb2
  · rw [SetTheory.le_relBoundingNumber_iff ⟨{f, g}, hunb2⟩]
    intro F hF
    by_contra hlt
    rw [not_le] at hlt
    have hsub1 : F.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have hle2 : #({x, y} : Set StrictMonoNat) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.pair_subset hx hy)
      rw [mk_pair_eq_two hxy] at hle2
      exact not_lt_of_ge hle2 hlt
    obtain ⟨h₀, hh₀⟩ := hF.nonempty
    apply hF
    refine ⟨intervalPartition h₀, fun h hh ↦ ?_⟩
    have heq : h = h₀ := hsub1 hh hh₀
    subst heq
    rw [rColRelForall, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hsub : {B ∈ (intervalPartition h).1 |
        (Set.Ico (h.1 n) (h.1 (n + 1)) ∩ B).Nonempty} ⊆
        {Set.Ico (h.1 n) (h.1 (n + 1))} := by
      rintro B ⟨⟨i, rfl⟩, x, hxI, hxB⟩
      rcases i with _ | m
      · simp only [Set.mem_Ico] at hxI hxB
        have hle : h.1 1 ≤ h.1 n := h.2.monotone hn
        omega
      · simp only [Set.mem_Ico] at hxI hxB
        have hm1_eq : m + 1 = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have hle : h.1 (m + 2) ≤ h.1 n := h.2.monotone hlt'
            omega
          · have hle : h.1 (n + 1) ≤ h.1 (m + 1) := h.2.monotone hgt'
            omega
        subst hm1_eq
        rfl
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

/-- Fact `\ref{fct:partbd}`(1) for $\iota = \forall$: if $k \le \ell$, then
$\mathbf{R}_\forall^{\mathrm{col}, \ell} \preceq_T \mathbf{R}_\forall^{\mathrm{col}, k}$. -/
theorem fact_partbd_forall_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (rColRelForall l) (rColRelForall k) :=
  ⟨id, id, fun _ _ h ↦ h.mono fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fct:partbd}`(1) for $\iota = \exists$: if $k \le \ell$, then
$\mathbf{R}_\exists^{\mathrm{col}, \ell} \preceq_T \mathbf{R}_\exists^{\mathrm{col}, k}$. -/
theorem fact_partbd_exists_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (rColRelExists l) (rColRelExists k) :=
  ⟨id, id, fun _ _ h ↦ Filter.Frequently.mono h fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fct:partbd}`(2): for every $k \in \omega$,
$\mathbf{R}_\exists^{\mathrm{col}, k} \preceq_T \mathbf{R}_\forall^{\mathrm{col}, k}$. -/
theorem fact_partbd_exists_le_forall (k : ℕ) :
    SetTheory.RelTukeyLe (rColRelExists k) (rColRelForall k) :=
  ⟨id, id, fun _ _ h ↦ Filter.Eventually.frequently h⟩

/-- Lemma `\ref{lem1:partbd}`: $\mathbf{R}_\forall^{\mathrm{col}, 2} \preceq_T \mathbb{I}$. -/
theorem lemma1_partbd :
    SetTheory.RelTukeyLe (rColRelForall 2) blassInclusionRel := by
  refine ⟨id, intervalPartition, fun f g hinc ↦ ?_⟩
  rw [blassInclusionRel, Filter.eventually_atTop] at hinc
  obtain ⟨M₀, hM₀⟩ := hinc
  let M := max M₀ 1
  obtain ⟨nM, hnM⟩ := hM₀ M (le_max_left _ _)
  rw [rColRelForall, Filter.eventually_atTop]
  refine ⟨nM, fun n hn ↦ ?_⟩
  have hsub : {B ∈ (intervalPartition g).1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty} ⊆
      Set.image (fun m : ℕ ↦ Set.Ico (g.1 m) (g.1 (m + 1)))
        {m : ℕ | M ≤ m ∧ (Set.Ico (f.1 n) (f.1 (n + 1)) ∩
          Set.Ico (g.1 m) (g.1 (m + 1))).Nonempty} := by
    rintro B ⟨⟨i, rfl⟩, x, hxI, hxB⟩
    have hi_ge : M ≤ i := by
      by_contra hlt
      have hi_lt : i < M := not_le.mp hlt
      have hfnM : f.1 nM ∈ Set.Ico (g.1 M) (g.1 (M + 1)) :=
        hnM ⟨le_rfl, f.2 (Nat.lt_succ_self nM)⟩
      simp only [Set.mem_Ico] at hxI hfnM
      have hfn : g.1 M ≤ f.1 n := le_trans hfnM.1 (f.2.monotone hn)
      rcases i with _ | k
      · simp only [Set.mem_Ico] at hxB
        have hle : g.1 1 ≤ g.1 M := g.2.monotone (by omega)
        omega
      · simp only [Set.mem_Ico] at hxB
        have hle : g.1 (k + 2) ≤ g.1 M := g.2.monotone (by omega)
        omega
    rcases i with _ | k
    · exact absurd hi_ge (by omega)
    · exact ⟨k + 1, ⟨hi_ge, x, hxI, hxB⟩, rfl⟩
  let idxSet := {m : ℕ | M ≤ m ∧ (Set.Ico (f.1 n) (f.1 (n + 1)) ∩
    Set.Ico (g.1 m) (g.1 (m + 1))).Nonempty}
  have hfin : idxSet.Finite := by
    refine Set.Finite.subset (Set.finite_Iio (f.1 (n + 1))) ?_
    rintro m ⟨_, x, hxI, hxG⟩
    simp only [Set.mem_Ico, Set.mem_Iio] at hxI hxG ⊢
    exact lt_of_le_of_lt (g.2.id_le m) (lt_of_le_of_lt hxG.1 hxI.2)
  have h_three : ∀ a b c : ℕ, a ∈ idxSet → b ∈ idxSet → c ∈ idxSet →
      a < b → b < c → False := by
    intro a b c ha hb hc hab hbc
    obtain ⟨j, hj⟩ := hM₀ b (le_trans (le_max_left M₀ 1) hb.1)
    obtain ⟨x₁, hx₁f, hx₁g⟩ := ha.2
    obtain ⟨x₃, hx₃f, hx₃g⟩ := hc.2
    simp only [Set.mem_Ico] at hx₁f hx₁g hx₃f hx₃g
    have hg1 : g.1 (a + 1) ≤ g.1 b := g.2.monotone hab
    have hg2 : g.1 (b + 1) ≤ g.1 c := g.2.monotone hbc
    have hfj_mem : f.1 j ∈ Set.Ico (g.1 b) (g.1 (b + 1)) :=
      hj ⟨le_rfl, f.2 (Nat.lt_succ_self j)⟩
    simp only [Set.mem_Ico] at hfj_mem
    have hlt_f : f.1 n < f.1 j := by omega
    have hnj : n < j := f.2.lt_iff_lt.mp hlt_f
    have hn1_le_j : n + 1 ≤ j := by omega
    have hfn1 : f.1 (n + 1) ≤ f.1 j := f.2.monotone hn1_le_j
    omega
  have hcard_le2 : idxSet.ncard ≤ 2 := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, h12, h13, h23⟩ :=
      (Set.two_lt_ncard hfin).mp hgt
    rcases lt_or_gt_of_ne h12 with h12' | h21'
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact h_three m₁ m₂ m₃ hm₁ hm₂ hm₃ h12' h23'
      · rcases lt_or_gt_of_ne h13 with h13' | h31'
        · exact h_three m₁ m₃ m₂ hm₁ hm₃ hm₂ h13' h32'
        · exact h_three m₃ m₁ m₂ hm₃ hm₁ hm₂ h31' h12'
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · exact h_three m₂ m₁ m₃ hm₂ hm₁ hm₃ h21' h13'
      · rcases lt_or_gt_of_ne h23 with h23' | h32'
        · exact h_three m₂ m₃ m₁ hm₂ hm₃ hm₁ h23' h31'
        · exact h_three m₃ m₂ m₁ hm₃ hm₂ hm₁ h32' h21'
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans hcard_le2)

private noncomputable def minBlocksSet (P : FinNatPartition) : InfiniteNat :=
  ⟨Set.image sInf P.1, by
    refine Set.Infinite.image (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_) P.2.1
    have hmem₁ : sInf B₁ ∈ B₁ := Nat.sInf_mem (P.2.2.1 B₁ hB₁).1
    have hmem₂ : sInf B₂ ∈ B₂ := Nat.sInf_mem (P.2.2.1 B₂ hB₂).1
    by_contra hne
    exact Set.disjoint_left.mp (P.2.2.2.1 hB₁ hB₂ hne) hmem₁ (heq ▸ hmem₂)⟩

/-- Lemma `\ref{lem2:partbd}` for $\iota = \forall$: $\mathbf{R}_\forall^k \preceq_T
\mathbf{R}_\forall^{\mathrm{col}, k}$. -/
theorem lemma2_partbd_forall (k : ℕ) :
    SetTheory.RelTukeyLe (rRelForall k) (rColRelForall k) := by
  refine ⟨id, minBlocksSet, fun f P hrel ↦ ?_⟩
  rw [rColRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  rw [rRelForall, Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  let colSet := {B ∈ P.1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty}
  have hfin := finite_blocks_meeting_Ico P (f.1 n) (f.1 (n + 1))
  have hsub : Set.Ico (f.1 n) (f.1 (n + 1)) ∩ (minBlocksSet P).1 ⊆ Set.image sInf colSet := by
    rintro x ⟨hxI, ⟨B, hBP, rfl⟩⟩
    exact ⟨B, ⟨hBP, sInf B, hxI, Nat.sInf_mem (P.2.2.1 B hBP).1⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans ((Set.ncard_image_le hfin).trans (hN n hn))

/-- Lemma `\ref{lem2:partbd}` for $\iota = \exists$: $\mathbf{R}_\exists^k \preceq_T
\mathbf{R}_\exists^{\mathrm{col}, k}$. -/
theorem lemma2_partbd_exists (k : ℕ) :
    SetTheory.RelTukeyLe (rRelExists k) (rColRelExists k) := by
  refine ⟨id, minBlocksSet, fun f P hrel ↦ ?_⟩
  change ∃ᶠ n in Filter.atTop, _ at hrel ⊢
  rw [Filter.frequently_atTop] at hrel ⊢
  intro N
  obtain ⟨n, hnN, hn_card⟩ := hrel N
  dsimp only [id_eq] at hn_card
  let colSet := {B ∈ P.1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty}
  have hfin := finite_blocks_meeting_Ico P (f.1 n) (f.1 (n + 1))
  have hsub : Set.Ico (f.1 n) (f.1 (n + 1)) ∩ (minBlocksSet P).1 ⊆ Set.image sInf colSet := by
    rintro x ⟨hxI, ⟨B, hBP, rfl⟩⟩
    exact ⟨B, ⟨hBP, sInf B, hxI, Nat.sInf_mem (P.2.2.1 B hBP).1⟩, rfl⟩
  exact ⟨n, hnN, (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans hn_card)⟩

/-- Corollary `\ref{a65}`: for any $k \ge 2$,
$\mathfrak{b} = \mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, 2}) =
\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, k})$ and
$\mathfrak{d} = \mathfrak{d}(\mathbf{R}_\forall^{\mathrm{col}, 2}) =
\mathfrak{d}(\mathbf{R}_\forall^{\mathrm{col}, k})$. -/
theorem corollary_a65 {k : ℕ} (hk : 2 ≤ k) :
    SetTheory.relBoundingNumber (rColRelForall k) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (rColRelForall k) = Cardinal.dominatingNumber := by
  have hk1 : 1 ≤ k := by omega
  have h_le_I : SetTheory.RelTukeyLe (rColRelForall k) blassInclusionRel :=
    (fact_partbd_forall_mono hk).trans lemma1_partbd
  have h_R_le : SetTheory.RelTukeyLe (rRelForall k) (rColRelForall k) :=
    lemma2_partbd_forall k
  have hunb_col : ∃ F : Set StrictMonoNat, SetTheory.IsRelUnbounded (rColRelForall k) F := by
    obtain ⟨ψMinus, _, hconn⟩ := h_R_le
    obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelForall hk1
    exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩
  have hdom_col : ∃ D : Set FinNatPartition, SetTheory.IsRelDominating (rColRelForall k) D := by
    obtain ⟨_, ψPlus, hconn⟩ := h_le_I
    obtain ⟨D, hD⟩ := exists_isRelDominating_blassInclusionRel
    exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩
  have hR := mainTheorem_one hk1
  have hbdd : SetTheory.relBoundingNumber (rColRelForall k) = Cardinal.boundingNumber := by
    apply le_antisymm
    · exact hR.1 ▸ h_R_le.relBoundingNumber_le (exists_isRelUnbounded_rRelForall hk1)
    · exact blassInclusionRel_boundingNumber ▸ h_le_I.relBoundingNumber_le hunb_col
  have hdom : SetTheory.relDominatingNumber (rColRelForall k) = Cardinal.dominatingNumber := by
    apply le_antisymm
    · exact blassInclusionRel_dominatingNumber ▸
        h_le_I.relDominatingNumber_le exists_isRelDominating_blassInclusionRel
    · exact hR.2.1 ▸ h_R_le.relDominatingNumber_le hdom_col
  exact ⟨hbdd, hdom⟩

/-- Fact `\ref{Nintervals}`: if $I_0, \dots, I_{N-1}$ are pairwise disjoint integer intervals
each having nonempty intersection with $I = [u, v)$, then at least $N - 2$ of them are subsets of
$I$. -/
theorem fact_Nintervals {N u v : ℕ} (a b : Fin N → ℕ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j)))
    (hmeet : ∀ i : Fin N, (Set.Ico u v ∩ Set.Ico (a i) (b i)).Nonempty) :
    N - 2 ≤ {i : Fin N | Set.Ico (a i) (b i) ⊆ Set.Ico u v}.ncard := by
  classical
  have hsub_compl : {i : Fin N | ¬ Set.Ico (a i) (b i) ⊆ Set.Ico u v} ⊆
      {i : Fin N | u ∈ Set.Ico (a i) (b i)} ∪ {i : Fin N | v - 1 ∈ Set.Ico (a i) (b i)} := by
    intro i hi
    simp only [Set.mem_ofPred_eq, Set.subset_def, Set.mem_Ico, not_forall] at hi
    obtain ⟨x, ⟨hax, hxb⟩, hnot_uv⟩ := hi
    obtain ⟨y, ⟨hyu, hyv⟩, ⟨hay, hyb⟩⟩ := hmeet i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    by_cases hau : a i < u
    · exact Or.inl ⟨hau.le, lt_of_le_of_lt hyu hyb⟩
    · have hu_le_ai : u ≤ a i := not_lt.mp hau
      have hv_le_x : v ≤ x := by omega
      exact Or.inr ⟨by omega, by omega⟩
  have hcard1 : {i : Fin N | u ∈ Set.Ico (a i) (b i)}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun i hi j hj ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hi hj
  have hcard2 : {i : Fin N | v - 1 ∈ Set.Ico (a i) (b i)}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun i hi j hj ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hi hj
  have hcompl_le2 : {i : Fin N | ¬ Set.Ico (a i) (b i) ⊆ Set.Ico u v}.ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub_compl (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (by omega))
  have huniv : ({i : Fin N | Set.Ico (a i) (b i) ⊆ Set.Ico u v} ∪
      {i : Fin N | ¬ Set.Ico (a i) (b i) ⊆ Set.Ico u v}).ncard = N := by
    have heq : {i : Fin N | Set.Ico (a i) (b i) ⊆ Set.Ico u v} ∪
        {i : Fin N | ¬ Set.Ico (a i) (b i) ⊆ Set.Ico u v} = Set.univ := by
      ext i; simp [em]
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdisj_c : Disjoint {i : Fin N | Set.Ico (a i) (b i) ⊆ Set.Ico u v}
      {i : Fin N | ¬ Set.Ico (a i) (b i) ⊆ Set.Ico u v} := by
    rw [Set.disjoint_left]; intro _ h1 h2; exact h2 h1
  rw [Set.ncard_union_eq hdisj_c] at huniv
  omega

/-- Lemma `\ref{lem3:partbd}`: $\mathbf{R}_\exists^{\mathrm{col}, 2} \preceq_T
\mathbb{I}^\perp$. -/
theorem lemma3_partbd :
    SetTheory.RelTukeyLe (rColRelExists 2) (SetTheory.relDual blassInclusionRel) := by
  classical
  refine ⟨id, intervalPartition, fun f g hnot ↦ ?_⟩
  rw [SetTheory.relDual_iff, blassInclusionRel, Filter.eventually_atTop] at hnot
  change ∃ᶠ n in Filter.atTop, _
  rw [Filter.frequently_atTop]
  intro N₀
  have hex_n : ∃ n : ℕ, N₀ ≤ n ∧ ∀ m : ℕ,
      ¬ Set.Ico (g.1 m) (g.1 (m + 1)) ⊆ Set.Ico (f.1 n) (f.1 (n + 1)) := by
    by_contra hall
    push Not at hall
    exact hnot ⟨N₀, hall⟩
  obtain ⟨n, hnN₀, hn⟩ := hex_n
  refine ⟨n, hnN₀, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hfin := finite_blocks_meeting_Ico (intervalPartition g) (f.1 n) (f.1 (n + 1))
  obtain ⟨B₀, hB₀, B₁, hB₁, B₂, hB₂, h01, h02, h12⟩ := (Set.two_lt_ncard hfin).mp hgt
  let e : Fin 3 → Set ℕ := ![B₀, B₁, B₂]
  have he_mem : ∀ i : Fin 3, e i ∈ {B ∈ (intervalPartition g).1 |
      (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty} := by
    intro i; fin_cases i <;> assumption
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e] at hij <;>
      first | rfl | exact absurd hij h01 | exact absurd hij.symm h01 |
        exact absurd hij h02 | exact absurd hij.symm h02 |
        exact absurd hij h12 | exact absurd hij.symm h12
  have hex_idx : ∀ i : Fin 3, ∃ k : ℕ,
      Set.Ico (if k = 0 then 0 else g.1 k) (g.1 (k + 1)) = e i := by
    intro i
    obtain ⟨k, hk⟩ := (he_mem i).1
    refine ⟨k, ?_⟩
    rcases k with _ | m
    · exact hk
    · exact hk
  let idx : Fin 3 → ℕ := fun i ↦ Classical.choose (hex_idx i)
  have hidx_eq : ∀ i : Fin 3, e i =
      Set.Ico (if idx i = 0 then 0 else g.1 (idx i)) (g.1 (idx i + 1)) :=
    fun i ↦ (Classical.choose_spec (hex_idx i)).symm
  let a : Fin 3 → ℕ := fun i ↦ if idx i = 0 then 0 else g.1 (idx i)
  let b : Fin 3 → ℕ := fun i ↦ g.1 (idx i + 1)
  have hdisj : Pairwise fun i j : Fin 3 ↦ Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j)) := by
    intro i j hij
    have hi_ne : e i ≠ e j := fun h ↦ hij (he_inj h)
    have hdisj_e : Disjoint (e i) (e j) :=
      (intervalPartition g).2.2.2.1 (he_mem i).1 (he_mem j).1 hi_ne
    simpa only [hidx_eq] using hdisj_e
  have hmeet : ∀ i : Fin 3, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ Set.Ico (a i) (b i)).Nonempty := by
    intro i
    have hm := (he_mem i).2
    simpa only [hidx_eq i] using hm
  have hNint := fact_Nintervals a b hdisj hmeet
  obtain ⟨i₀, hi₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega :
    0 < {i : Fin 3 | Set.Ico (a i) (b i) ⊆ Set.Ico (f.1 n) (f.1 (n + 1))}.ncard)
  simp only [Set.mem_ofPred_eq, a, b] at hi₀
  rcases hidx₀ : idx i₀ with _ | m
  · rw [hidx₀] at hi₀
    simp only [↓reduceIte] at hi₀
    have hsub1 : Set.Ico (g.1 0) (g.1 1) ⊆ Set.Ico 0 (g.1 1) :=
      Set.Ico_subset_Ico_left (Nat.zero_le _)
    exact hn 0 (hsub1.trans hi₀)
  · rw [hidx₀] at hi₀
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hi₀
    exact hn (m + 1) hi₀

/-- Corollary `\ref{a66}`: for any $k \ge 2$,
$\mathfrak{b} = \mathfrak{d}(\mathbf{R}_\exists^{\mathrm{col}, 2}) =
\mathfrak{d}(\mathbf{R}_\exists^{\mathrm{col}, k})$ and
$\mathfrak{d} = \mathfrak{b}(\mathbf{R}_\exists^{\mathrm{col}, 2}) =
\mathfrak{b}(\mathbf{R}_\exists^{\mathrm{col}, k})$. -/
theorem corollary_a66 {k : ℕ} (hk : 2 ≤ k) :
    SetTheory.relDominatingNumber (rColRelExists k) = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber (rColRelExists k) = Cardinal.dominatingNumber := by
  have hk1 : 1 ≤ k := by omega
  have h_le_Idual : SetTheory.RelTukeyLe (rColRelExists k) (SetTheory.relDual blassInclusionRel) :=
    (fact_partbd_exists_mono hk).trans lemma3_partbd
  have h_R_le : SetTheory.RelTukeyLe (rRelExists k) (rColRelExists k) :=
    lemma2_partbd_exists k
  have hunb_col : ∃ F : Set StrictMonoNat, SetTheory.IsRelUnbounded (rColRelExists k) F := by
    obtain ⟨ψMinus, _, hconn⟩ := h_R_le
    obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelExists k
    exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩
  have hdom_col : ∃ D : Set FinNatPartition, SetTheory.IsRelDominating (rColRelExists k) D := by
    obtain ⟨_, ψPlus, hconn⟩ := h_le_Idual
    have hdom_Idual : ∃ D : Set StrictMonoNat,
        SetTheory.IsRelDominating (SetTheory.relDual blassInclusionRel) D := by
      simp only [SetTheory.isRelDominating_relDual_iff]
      exact exists_isRelUnbounded_blassInclusionRel
    obtain ⟨D, hD⟩ := hdom_Idual
    exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩
  have hR := corollary_a32 hk1
  have hdom : SetTheory.relDominatingNumber (rColRelExists k) = Cardinal.boundingNumber := by
    apply le_antisymm
    · have hdom_Idual : ∃ D : Set StrictMonoNat,
          SetTheory.IsRelDominating (SetTheory.relDual blassInclusionRel) D := by
        simp only [SetTheory.isRelDominating_relDual_iff]
        exact exists_isRelUnbounded_blassInclusionRel
      have h1 := h_le_Idual.relDominatingNumber_le hdom_Idual
      simpa only [SetTheory.relDominatingNumber_relDual, blassInclusionRel_boundingNumber] using h1
    · exact hR.1 ▸ h_R_le.relDominatingNumber_le hdom_col
  have hbdd : SetTheory.relBoundingNumber (rColRelExists k) = Cardinal.dominatingNumber := by
    apply le_antisymm
    · exact hR.2 ▸ h_R_le.relBoundingNumber_le (exists_isRelUnbounded_rRelExists k)
    · have h1 := h_le_Idual.relBoundingNumber_le hunb_col
      simpa only [SetTheory.relBoundingNumber_relDual, blassInclusionRel_dominatingNumber] using h1
  exact ⟨hdom, hbdd⟩

/-- Theorem `\ref{mthmthird}`: for every $k \ge 2$,
$\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, k}) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}_\forall^{\mathrm{col}, k}) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{R}_\exists^{\mathrm{col}, k}) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{R}_\exists^{\mathrm{col}, k}) = \mathfrak{b}$. -/
theorem mainTheorem_third {k : ℕ} (hk : 2 ≤ k) :
    SetTheory.relBoundingNumber (rColRelForall k) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (rColRelForall k) = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber (rColRelExists k) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (rColRelExists k) = Cardinal.boundingNumber := by
  have hforall := corollary_a65 hk
  have hexists := corollary_a66 hk
  exact ⟨hforall.1, hforall.2, hexists.2, hexists.1⟩

end Papers.arxiv_2605_21215
