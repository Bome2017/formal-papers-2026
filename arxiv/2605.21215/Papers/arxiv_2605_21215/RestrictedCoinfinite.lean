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
# Restricted Co-Infinite Interval Relational Systems

This module formalizes the restricted interval relational systems
$\mathbf{L}_\iota^k = \langle \mathbf{D}_k, [\omega]^*, \sqsubset_\iota^k \rangle$ of Cardona and
Marton (`arXiv:2605.21215`, Section 1 Theorem C `\ref{mthmfive}` and Section 2 up to Corollary
`\ref{a81}`), proving $\mathfrak{b}(\mathbf{L}_\forall^k) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{L}_\forall^k) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{L}_\exists^k) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{L}_\exists^k) = \mathfrak{b}$ for all $k > 0$, along with the boundary
cases $k = 0$ ($\mathfrak{b}(\mathbf{L}_\forall^0) = 1$, no dominating family for
$\mathbf{L}_\forall^0$, and $\mathfrak{d}(\mathbf{L}_\exists^0) = \mathfrak{b}$,
$\mathfrak{b}(\mathbf{L}_\exists^0) = \mathfrak{d}$).

## Main declarations

- Degenerate $k = 0$ for $\mathbf{L}_\forall^0$: `not_lRelForall_zero`,
  `lRelForall_zero_boundingNumber`, `not_exists_isRelDominating_lRelForall_zero`.
- Monotonicity and comparison with $\mathbf{R}_\iota^k$ (Fact `\ref{fac:basL}`):
  `fact_basL_forall_mono`, `fact_basL_exists_mono`, `fact_basL_exists_le_forall`,
  `fact_basL_r_le_l_forall`, `fact_basL_r_le_l_exists`.
- Universal restricted systems $\mathbf{L}_\forall^k$: `lemma_forleq` (Lemma `\ref{lem:forleq}`),
  `lemma_forgeq` (Lemma `\ref{lem:forgeq}`), `corollary_a80` (Corollary `\ref{a80}`).
- Existential restricted systems $\mathbf{L}_\exists^k$: `lemma_rlEx0_le_1`
  (Lemma `\ref{lem:RLex0<1}`), `lemma_rsL` (Lemma `\ref{lem:RsL}`),
  `corollary_lem_f1` (Corollary `\ref{lem:f1}`), `corollary_a81` (Corollary `\ref{a81}`),
  `mainTheorem_five` (Theorem `\ref{mthmfive}`).

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): Theorem `\ref{mthmfive}` (`mainTheorem_five`).
  - Section 2: Remark (p. 9), Fact `\ref{fac:basL}`, Lemma `\ref{lem:forleq}`,
    Lemma `\ref{lem:forgeq}`, Corollary `\ref{a80}`, Lemma `\ref{lem:RLex0<1}`,
    Lemma `\ref{lem:RsL}`, Corollary `\ref{lem:f1}`, Corollary `\ref{a81}`.
-/

@[expose] public section

open Filter Set
open scoped Cardinal

namespace Papers.arxiv_2605_21215

private def toStrictMonoNat {k : ℕ} (f : BoundedStepStrictMono k) : StrictMonoNat :=
  ⟨f.1, f.2.1⟩

private def toInfiniteNat (X : CoinfiniteNat) : InfiniteNat :=
  ⟨X.1, X.2.1⟩

private def stepUpBounded {k l : ℕ} (hkl : k ≤ l) (f : BoundedStepStrictMono l) :
    BoundedStepStrictMono k :=
  ⟨f.1, f.2.1, fun n ↦ lt_of_le_of_lt hkl (f.2.2 n)⟩

private theorem strictMono_add_le {f : ℕ → ℕ} (hf : StrictMono f) (m d : ℕ) :
    f m + d ≤ f (m + d) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hlt : f (m + r) < f (m + r + 1) := hf (Nat.lt_succ_self (m + r))
    have heq : m + (r + 1) = m + r + 1 := by omega
    rw [heq]
    omega

private def skipStepBounded (k : ℕ) (f : StrictMonoNat) : BoundedStepStrictMono k :=
  ⟨fun n ↦ f.1 ((k + 1) * n),
    f.2.comp (fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab (by omega)),
    fun n ↦ by
      dsimp only
      have hdiff : (k + 1) * n + (k + 1) ≤ (k + 1) * (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hle : f.1 ((k + 1) * n) + (k + 1) ≤ f.1 ((k + 1) * n + (k + 1)) :=
        strictMono_add_le f.2 ((k + 1) * n) (k + 1)
      have hmono : f.1 ((k + 1) * n + (k + 1)) ≤ f.1 ((k + 1) * (n + 1)) :=
        f.2.monotone hdiff
      omega⟩

/-! ### Degenerate case $k = 0$ and monotonicity (Fact `\ref{fac:basL}`) -/

/-- Degenerate case $k = 0$ (Section 2 Remark): no co-infinite set $X \in [\omega]^*$ can avoid
all but finitely many intervals $[f(n), f(n+1))$ of $f \in \mathbf{D}_0$. -/
theorem not_lRelForall_zero (f : BoundedStepStrictMono 0) (X : CoinfiniteNat) :
    ¬ lRelForall 0 f X :=
  not_rRelForall_zero (toStrictMonoNat f) (toInfiniteNat X)

/-- For $k = 0$, $\mathfrak{b}(\mathbf{L}_\forall^0) = 1$. -/
theorem lRelForall_zero_boundingNumber :
    SetTheory.relBoundingNumber (lRelForall 0) = 1 := by
  apply le_antisymm
  · obtain ⟨f₀⟩ := instNonemptyBoundedStepStrictMono 0
    have hunb : SetTheory.IsRelUnbounded (lRelForall 0) {f₀} := by
      rintro ⟨X, hX⟩
      exact not_lRelForall_zero f₀ X (hX f₀ (Set.mem_singleton f₀))
    simpa only [Cardinal.mk_singleton] using SetTheory.relBoundingNumber_le_of_isRelUnbounded hunb
  · rw [SetTheory.le_relBoundingNumber_iff]
    · intro F hF
      obtain ⟨f, hf⟩ := hF.nonempty
      have h1 : #({f} : Set (BoundedStepStrictMono 0)) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hf)
      simpa only [Cardinal.mk_singleton] using h1
    · obtain ⟨f₀⟩ := instNonemptyBoundedStepStrictMono 0
      exact ⟨{f₀}, by rintro ⟨X, hX⟩; exact not_lRelForall_zero f₀ X (hX f₀ rfl)⟩

/-- For $k = 0$, no dominating family exists for $\mathbf{L}_\forall^0$. -/
theorem not_exists_isRelDominating_lRelForall_zero :
    ¬ ∃ D : Set CoinfiniteNat, SetTheory.IsRelDominating (lRelForall 0) D := by
  rintro ⟨D, hD⟩
  obtain ⟨f₀⟩ := instNonemptyBoundedStepStrictMono 0
  obtain ⟨X, _, hrel⟩ := hD f₀
  exact not_lRelForall_zero f₀ X hrel

/-- Fact `\ref{fac:basL}`(1) for $\iota = \forall$: if $k \le \ell$, then
$\mathbf{L}_\forall^\ell \preceq_T \mathbf{L}_\forall^k$. -/
theorem fact_basL_forall_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (lRelForall l) (lRelForall k) :=
  ⟨stepUpBounded hkl, id, fun _ _ h ↦ h.mono fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fac:basL}`(1) for $\iota = \exists$: if $k \le \ell$, then
$\mathbf{L}_\exists^\ell \preceq_T \mathbf{L}_\exists^k$. -/
theorem fact_basL_exists_mono {k l : ℕ} (hkl : k ≤ l) :
    SetTheory.RelTukeyLe (lRelExists l) (lRelExists k) :=
  ⟨stepUpBounded hkl, id, fun _ _ h ↦ Filter.Frequently.mono h fun _ hn ↦ hn.trans hkl⟩

/-- Fact `\ref{fac:basL}`(2): for every $k \in \omega$, $\mathbf{L}_\exists^k \preceq_T
\mathbf{L}_\forall^k$. -/
theorem fact_basL_exists_le_forall (k : ℕ) :
    SetTheory.RelTukeyLe (lRelExists k) (lRelForall k) :=
  ⟨id, id, fun _ _ h ↦ Filter.Eventually.frequently h⟩

/-- Fact `\ref{fac:basL}`(3) for $\iota = \forall$: for every $k \in \omega$,
$\mathbf{R}_\forall^k \preceq_T \mathbf{L}_\forall^k$. -/
theorem fact_basL_r_le_l_forall (k : ℕ) :
    SetTheory.RelTukeyLe (rRelForall k) (lRelForall k) := by
  refine ⟨skipStepBounded k, toInfiniteNat, fun f X hrel ↦ ?_⟩
  rw [lRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  rw [rRelForall, Filter.eventually_atTop]
  refine ⟨(k + 1) * N, fun n hn ↦ ?_⟩
  have hq_ge : N ≤ n / (k + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_comm (k + 1) N ▸ hn)
  have hsub : Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1 ⊆
      Set.Ico ((skipStepBounded k f).1 (n / (k + 1)))
        ((skipStepBounded k f).1 (n / (k + 1) + 1)) ∩ X.1 := by
    intro x ⟨hxI, hxX⟩
    simp only [skipStepBounded, Set.mem_Ico] at hxI ⊢
    have hlow : (k + 1) * (n / (k + 1)) ≤ n := Nat.mul_div_le n (k + 1)
    have hhigh : n + 1 ≤ (k + 1) * (n / (k + 1) + 1) := by
      have hlt : n < (k + 1) * (n / (k + 1) + 1) := Nat.lt_mul_div_succ n (by omega)
      omega
    exact ⟨⟨le_trans (f.2.monotone hlow) hxI.1,
      lt_of_lt_of_le hxI.2 (f.2.monotone hhigh)⟩, hxX⟩
  exact (Set.ncard_le_ncard hsub ((Set.finite_Ico _ _).inter_of_left _)).trans (hN _ hq_ge)

/-- Fact `\ref{fac:basL}`(3) for $\iota = \exists$: for every $k \in \omega$,
$\mathbf{R}_\exists^k \preceq_T \mathbf{L}_\exists^k$. -/
theorem fact_basL_r_le_l_exists (k : ℕ) :
    SetTheory.RelTukeyLe (rRelExists k) (lRelExists k) := by
  refine ⟨skipStepBounded k, toInfiniteNat, fun f X hrel ↦ ?_⟩
  change ∃ᶠ n in Filter.atTop, _ at hrel ⊢
  rw [Filter.frequently_atTop] at hrel ⊢
  intro N
  obtain ⟨q, hqN, hq_card⟩ := hrel N
  refine ⟨(k + 1) * q, by nlinarith, ?_⟩
  have hsub : Set.Ico (f.1 ((k + 1) * q)) (f.1 ((k + 1) * q + 1)) ∩ X.1 ⊆
      Set.Ico ((skipStepBounded k f).1 q) ((skipStepBounded k f).1 (q + 1)) ∩ X.1 := by
    intro x ⟨hxI, hxX⟩
    simp only [skipStepBounded, Set.mem_Ico] at hxI ⊢
    have hhigh : (k + 1) * q + 1 ≤ (k + 1) * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact ⟨⟨hxI.1, lt_of_lt_of_le hxI.2 (f.2.monotone hhigh)⟩, hxX⟩
  exact (Set.ncard_le_ncard hsub ((Set.finite_Ico _ _).inter_of_left _)).trans hq_card

/-! ### Universal restricted systems $\mathbf{L}_\forall^k$ -/

private def sparseCoinfinite (f : StrictMonoNat) : CoinfiniteNat :=
  ⟨Set.range (blassSparseSeq f),
    Set.infinite_range_of_injective (strictMono_blassSparseSeq f).injective,
    by
      have hinj : Function.Injective (fun n : ℕ ↦ blassSparseSeq f n + 1) := by
        intro a b h
        dsimp only at h
        exact (strictMono_blassSparseSeq f).injective (by omega)
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
      dsimp only at hm
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hstep : blassSparseSeq f m < blassSparseSeq f (m + 1) :=
          (strictMono_blassSparseSeq f) (Nat.lt_succ_self m)
        have hle : blassSparseSeq f (m + 1) ≤ blassSparseSeq f n :=
          (strictMono_blassSparseSeq f).monotone hlt
        omega
      · omega
      · have h1 : blassSparseSeq f n + 1 ≤ f.1 (blassSparseSeq f n + 1) := by
          simpa only [id_eq] using f.2.id_le (blassSparseSeq f n + 1)
        have h2 : blassSparseSeq f (n + 1) ≤ blassSparseSeq f m :=
          (strictMono_blassSparseSeq f).monotone hgt
        have hdef : blassSparseSeq f (n + 1) = f.1 (blassSparseSeq f n + 1) + 1 := rfl
        omega⟩

/-- Lemma `\ref{lem:forleq}`: for any $k > 0$, $\mathbf{L}_\forall^k \preceq_T \mathbf{D}$. -/
theorem lemma_forleq {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyLe (lRelForall k) SetTheory.eventuallyLeStrictMono := by
  let ψMinus : BoundedStepStrictMono k → StrictMonoNat :=
    fun h ↦ ⟨fun n ↦ h.1 (n + 1), h.2.1.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)⟩
  refine ⟨ψMinus, sparseCoinfinite, fun h f hle ↦ ?_⟩
  rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop] at hle
  obtain ⟨N₀, hN₀⟩ := hle
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₀ ≤ blassSparseSeq f N₁ :=
    ⟨N₀, (strictMono_blassSparseSeq f).id_le N₀⟩
  rw [lRelForall, Filter.eventually_atTop]
  refine ⟨blassSparseSeq f N₁ + 2, fun n hn ↦ ?_⟩
  have hle1 : (Set.Ico (h.1 n) (h.1 (n + 1)) ∩ (sparseCoinfinite f).1).ncard ≤ 1 := by
    refine (Set.ncard_le_one ((Set.finite_Ico _ _).inter_of_left _)).mpr ?_
    rintro x ⟨hx_ico, j, rfl⟩ y ⟨hy_ico, m, rfl⟩
    suffices hjm : j = m by subst hjm; rfl
    by_contra hne
    have hlt_case : ∀ a b : ℕ,
        blassSparseSeq f a ∈ Set.Ico (h.1 n) (h.1 (n + 1)) →
        blassSparseSeq f b ∈ Set.Ico (h.1 n) (h.1 (n + 1)) → a < b → False := by
      intro a b ha hb hab
      simp only [Set.mem_Ico] at ha hb
      have ha_gt : N₁ < a := by
        rw [← (strictMono_blassSparseSeq f).lt_iff_lt]
        have hhn : n ≤ h.1 n := by simpa only [id_eq] using h.2.1.id_le n
        omega
      have ha_ge : N₀ ≤ blassSparseSeq f a :=
        le_trans hN₁ ((strictMono_blassSparseSeq f).monotone ha_gt.le)
      have h1 : n + 1 ≤ blassSparseSeq f a + 1 := by
        have hhn : n ≤ h.1 n := by simpa only [id_eq] using h.2.1.id_le n
        omega
      have h2 : h.1 (n + 1) ≤ h.1 (blassSparseSeq f a + 1) := h.2.1.monotone h1
      have h3 : h.1 (blassSparseSeq f a + 1) < blassSparseSeq f (a + 1) := by
        have hle' := hN₀ (blassSparseSeq f a) ha_ge
        dsimp only [ψMinus] at hle'
        have hfmono : f.1 (blassSparseSeq f a) ≤ f.1 (blassSparseSeq f a + 1) :=
          f.2.monotone (Nat.le_succ _)
        have hdef : blassSparseSeq f (a + 1) = f.1 (blassSparseSeq f a + 1) + 1 := rfl
        omega
      have h4 : blassSparseSeq f (a + 1) ≤ blassSparseSeq f b :=
        (strictMono_blassSparseSeq f).monotone hab
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact False.elim (hlt_case j m hx_ico hy_ico hlt)
    · exact False.elim (hlt_case m j hy_ico hx_ico hgt)
  exact hle1.trans hk

private noncomputable def jump2kSeq (k : ℕ) (X : CoinfiniteNat) (n : ℕ) : ℕ :=
  enumInf (toInfiniteNat X) (countLt (toInfiniteNat X) n + 2 * k) + 1

private theorem jump2kSeq_ico_ncard_gt (k : ℕ) (X : CoinfiniteNat) (n : ℕ) :
    2 * k < (Set.Ico n (jump2kSeq k X n) ∩ X.1).ncard := by
  classical
  let X' := toInfiniteNat X
  let i := countLt X' n
  have hn_le : n ≤ enumInf X' i := (countLt_le_iff_le_enumInf X').mp le_rfl
  have he_le : enumInf X' i ≤ enumInf X' (i + 2 * k) :=
    (strictMono_enumInf X').monotone (Nat.le_add_right i (2 * k))
  have hlt_jump : n ≤ jump2kSeq k X n := by
    dsimp only [jump2kSeq, i, X'] at hn_le he_le ⊢
    omega
  have hadd := countLt_add_ico_ncard X' hlt_jump
  have hc_hi : countLt X' (jump2kSeq k X n) = i + 2 * k + 1 := by
    have h1 := countLt_add_ico_ncard X' (Nat.le_add_right (enumInf X' (i + 2 * k)) 1)
    have hc_enum : countLt X' (enumInf X' (i + 2 * k)) = i + 2 * k :=
      Nat.count_nth_of_infinite X'.2 (i + 2 * k)
    have hmem_single : Set.Ico (enumInf X' (i + 2 * k)) (enumInf X' (i + 2 * k) + 1) ∩ X'.1 =
        {enumInf X' (i + 2 * k)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ by omega, ?_⟩
      rintro rfl
      exact ⟨⟨le_rfl, Nat.lt_succ_self _⟩, enumInf_mem X' (i + 2 * k)⟩
    have hcard1 :
        (Set.Ico (enumInf X' (i + 2 * k)) (enumInf X' (i + 2 * k) + 1) ∩ X'.1).ncard = 1 := by
      rw [hmem_single, Set.ncard_singleton]
    dsimp only [jump2kSeq, i, X'] at h1 hc_enum hcard1 ⊢
    omega
  rw [hc_hi] at hadd
  change i + (Set.Ico n (jump2kSeq k X n) ∩ X.1).ncard = i + 2 * k + 1 at hadd
  omega

private def rapidStepSeq (k : ℕ) (h : StrictMonoNat) : ℕ → ℕ
  | 0 => 0
  | n + 1 => k + 1 + rapidStepSeq k h n + h.1 (rapidStepSeq k h n)

private def rapidStepBounded (k : ℕ) (h : StrictMonoNat) : BoundedStepStrictMono k :=
  ⟨rapidStepSeq k h,
    strictMono_nat_of_lt_succ fun n ↦ by
      simp only [rapidStepSeq]
      omega,
    fun n ↦ by
      simp only [rapidStepSeq]
      omega⟩

/-- Lemma `\ref{lem:forgeq}`: for any $k \in \omega$, $(\mathbf{L}_\forall^k)^\perp \preceq_T
\mathbf{D}^\perp$. -/
theorem lemma_forgeq (k : ℕ) :
    SetTheory.RelTukeyLe (SetTheory.relDual (lRelForall k))
      (SetTheory.relDual SetTheory.eventuallyLeStrictMono) := by
  let ψMinus : CoinfiniteNat → StrictMonoNat :=
    fun X ↦ ⟨SetTheory.strictMonoMajorant (jump2kSeq k X),
      SetTheory.strictMono_strictMonoMajorant (jump2kSeq k X)⟩
  refine ⟨ψMinus, rapidStepBounded k, fun X h hnot ↦ ?_⟩
  rw [SetTheory.relDual_iff, SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop] at hnot
  rw [SetTheory.relDual_iff, lRelForall, Filter.eventually_atTop]
  rintro ⟨N, hN⟩
  have hex_m : ∃ m : ℕ, (rapidStepBounded k h).1 N ≤ m ∧
      (ψMinus X).1 m < h.1 m := by
    by_contra hall
    push Not at hall
    exact hnot ⟨(rapidStepBounded k h).1 N, hall⟩
  obtain ⟨m, hm_ge, hm_gt⟩ := hex_m
  have hex_n : ∃ n : ℕ, m < (rapidStepBounded k h).1 (N + n + 1) := by
    have hid : N + m + 1 ≤ (rapidStepBounded k h).1 (N + m + 1) := by
      simpa only [id_eq] using (rapidStepBounded k h).2.1.id_le (N + m + 1)
    exact ⟨m, by omega⟩
  let d := Nat.find hex_n
  have hd_hi : m < (rapidStepBounded k h).1 (N + d + 1) := Nat.find_spec hex_n
  have hd_lo : (rapidStepBounded k h).1 (N + d) ≤ m := by
    rcases hd_eq : d with _ | r
    · exact hm_ge
    · exact not_lt.mp (Nat.find_min hex_n (by omega : r < d))
  have hjump_le : jump2kSeq k X m < (rapidStepBounded k h).1 (N + d + 2) := by
    have h1 : jump2kSeq k X m ≤ (ψMinus X).1 m :=
      SetTheory.le_strictMonoMajorant (jump2kSeq k X) m
    have h2 : h.1 m < h.1 ((rapidStepBounded k h).1 (N + d + 1)) := h.2 hd_hi
    have h3 : (rapidStepBounded k h).1 (N + d + 2) =
        k + 1 + (rapidStepBounded k h).1 (N + d + 1) +
          h.1 ((rapidStepBounded k h).1 (N + d + 1)) := rfl
    omega
  have hsub : Set.Ico m (jump2kSeq k X m) ∩ X.1 ⊆
      Set.Ico ((rapidStepBounded k h).1 (N + d))
        ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1 := by
    intro x ⟨hxI, hxX⟩
    simp only [Set.mem_Ico] at hxI ⊢
    exact ⟨⟨le_trans hd_lo hxI.1, lt_trans hxI.2 hjump_le⟩, hxX⟩
  have hgt_2k : 2 * k < (Set.Ico ((rapidStepBounded k h).1 (N + d))
      ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1).ncard :=
    lt_of_lt_of_le (jump2kSeq_ico_ncard_gt k X m)
      (Set.ncard_le_ncard hsub ((Set.finite_Ico _ _).inter_of_left _))
  have hdisj : Disjoint
      (Set.Ico ((rapidStepBounded k h).1 (N + d)) ((rapidStepBounded k h).1 (N + d + 1)) ∩ X.1)
      (Set.Ico ((rapidStepBounded k h).1 (N + d + 1))
        ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2
    omega
  have hunion :
      (Set.Ico ((rapidStepBounded k h).1 (N + d)) ((rapidStepBounded k h).1 (N + d + 1)) ∩ X.1) ∪
      (Set.Ico ((rapidStepBounded k h).1 (N + d + 1))
        ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1) =
      Set.Ico ((rapidStepBounded k h).1 (N + d))
        ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1 := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    have hlt1 : (rapidStepBounded k h).1 (N + d) ≤ (rapidStepBounded k h).1 (N + d + 1) :=
      (rapidStepBounded k h).2.1.monotone (by omega)
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨_, h2⟩, h3⟩)
      · exact ⟨⟨h1, lt_of_lt_of_le h2 ((rapidStepBounded k h).2.1.monotone (by omega))⟩, h3⟩
      · exact ⟨⟨le_trans hlt1 ‹_›, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x < (rapidStepBounded k h).1 (N + d + 1)
      · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
      · exact Or.inr ⟨⟨not_lt.mp hx, h2⟩, h3⟩
  have hsum : 2 * k <
      (Set.Ico ((rapidStepBounded k h).1 (N + d))
        ((rapidStepBounded k h).1 (N + d + 1)) ∩ X.1).ncard +
      (Set.Ico ((rapidStepBounded k h).1 (N + d + 1))
        ((rapidStepBounded k h).1 (N + d + 2)) ∩ X.1).ncard := by
    rw [← Set.ncard_union_eq hdisj, hunion]
    exact hgt_2k
  have hc1 := hN (N + d) (Nat.le_add_right N d)
  have hc2 := hN (N + d + 1) (by omega)
  have heq_step : N + d + 1 + 1 = N + d + 2 := by omega
  rw [heq_step] at hc2
  omega

/-- Corollary `\ref{a80}`: for any fixed $k > 0$, $\mathfrak{b}(\mathbf{L}_\forall^k) =
\mathfrak{b}$ and $\mathfrak{d}(\mathbf{L}_\forall^k) = \mathfrak{d}$. -/
theorem corollary_a80 {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.relBoundingNumber (lRelForall k) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (lRelForall k) = Cardinal.dominatingNumber := by
  have hle_D : SetTheory.RelTukeyLe (lRelForall k) SetTheory.eventuallyLeStrictMono :=
    lemma_forleq hk
  have hdual : SetTheory.RelTukeyLe (SetTheory.relDual (lRelForall k))
      (SetTheory.relDual SetTheory.eventuallyLeStrictMono) :=
    lemma_forgeq k
  have hunb_L : ∃ F : Set (BoundedStepStrictMono k), SetTheory.IsRelUnbounded (lRelForall k) F := by
    obtain ⟨ψMinus, _, hconn⟩ := fact_basL_r_le_l_forall k
    obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelForall hk
    exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩
  have hdom_L : ∃ D : Set CoinfiniteNat, SetTheory.IsRelDominating (lRelForall k) D := by
    obtain ⟨_, ψPlus, hconn⟩ := hle_D
    obtain ⟨D, hD⟩ := SetTheory.exists_isRelDominating_eventuallyLeStrictMono
    exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩
  have hbdd : SetTheory.relBoundingNumber (lRelForall k) = Cardinal.boundingNumber := by
    apply le_antisymm
    · have hdom_dual : ∃ D : Set {f // StrictMono f},
          SetTheory.IsRelDominating (SetTheory.relDual SetTheory.eventuallyLeStrictMono) D := by
        simp only [SetTheory.isRelDominating_relDual_iff]
        exact SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono
      have h1 := hdual.relDominatingNumber_le hdom_dual
      simpa only [SetTheory.relDominatingNumber_relDual,
        SetTheory.relBoundingNumber_eventuallyLeStrictMono] using h1
    · have h1 := hle_D.relBoundingNumber_le hunb_L
      simpa only [SetTheory.relBoundingNumber_eventuallyLeStrictMono] using h1
  have hdom : SetTheory.relDominatingNumber (lRelForall k) = Cardinal.dominatingNumber := by
    apply le_antisymm
    · have h1 :=
        hle_D.relDominatingNumber_le SetTheory.exists_isRelDominating_eventuallyLeStrictMono
      simpa only [SetTheory.relDominatingNumber_eventuallyLeStrictMono] using h1
    · have hunb_dual : ∃ F : Set CoinfiniteNat,
          SetTheory.IsRelUnbounded (SetTheory.relDual (lRelForall k)) F := by
        simp only [SetTheory.isRelUnbounded_relDual_iff]
        exact hdom_L
      have h1 := hdual.relBoundingNumber_le hunb_dual
      simpa only [SetTheory.relBoundingNumber_relDual,
        SetTheory.relDominatingNumber_eventuallyLeStrictMono] using h1
  exact ⟨hbdd, hdom⟩

/-! ### Existential restricted systems $\mathbf{L}_\exists^k$ -/

/-- Lemma `\ref{lem:RLex0<1}`: $\mathbf{L}_\exists^0 \preceq_T \mathbf{L}_\exists^1$. -/
theorem lemma_rlEx0_le_1 :
    SetTheory.RelTukeyLe (lRelExists 0) (lRelExists 1) := by
  let ψMinus : BoundedStepStrictMono 0 → BoundedStepStrictMono 1 :=
    fun f ↦ ⟨fun n ↦ f.1 (2 * n),
      strictMono_nat_of_lt_succ fun n ↦ f.2.1 (by omega),
      fun n ↦ by
        dsimp only
        have hlt1 : f.1 (2 * n) < f.1 (2 * n + 1) := f.2.1 (by omega)
        have hlt2 : f.1 (2 * n + 1) < f.1 (2 * (n + 1)) := f.2.1 (by omega)
        omega⟩
  refine ⟨ψMinus, id, fun f X hrel ↦ ?_⟩
  change ∃ᶠ n in Filter.atTop, _ at hrel ⊢
  rw [Filter.frequently_atTop] at hrel ⊢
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
    have hlt1 : f.1 (2 * n) ≤ f.1 (2 * n + 1) := f.2.1.monotone (by omega)
    have heq2 : f.1 (2 * n + 2) = f.1 (2 * (n + 1)) := congrArg f.1 (by omega)
    rw [heq2]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨_, h2⟩, h3⟩)
      · exact ⟨⟨h1, lt_of_lt_of_le h2 (f.2.1.monotone (by omega))⟩, h3⟩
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

/-- Lemma `\ref{lem:RsL}`: $\mathbf{L}_\exists^1 \cong_T \mathbf{R}_\exists^1$. -/
theorem lemma_rsL :
    SetTheory.RelTukeyEquiv (lRelExists 1) (rRelExists 1) := by
  classical
  refine ⟨?_, fact_basL_r_le_l_exists 1⟩
  obtain ⟨X₀⟩ := instNonemptyCoinfiniteNat
  let ψPlus : InfiniteNat → CoinfiniteNat :=
    fun X ↦ if h : X.1ᶜ.Infinite then ⟨X.1, X.2, h⟩ else X₀
  refine ⟨toStrictMonoNat, ψPlus, fun f X hrel ↦ ?_⟩
  change ∃ᶠ n in Filter.atTop, _ at hrel ⊢
  rw [Filter.frequently_atTop] at hrel ⊢
  have hcoinf : X.1ᶜ.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rw [bddAbove_def]
    rintro ⟨B, hB⟩
    obtain ⟨n, hnB, hn_card⟩ := hrel (B + 1)
    dsimp only [toStrictMonoNat] at hn_card
    have hfn_gt : B < f.1 n := by
      have hid : B + 1 ≤ f.1 (B + 1) := by simpa only [id_eq] using f.2.1.id_le (B + 1)
      have hmono : f.1 (B + 1) ≤ f.1 n := f.2.1.monotone hnB
      omega
    have hcompl_nonempty : (Set.Ico (f.1 n) (f.1 (n + 1)) \ X.1).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hstep := f.2.2 n
      have hm0 : f.1 n ∈ Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1 :=
        ⟨⟨le_rfl, by omega⟩, hemp ⟨le_rfl, by omega⟩⟩
      have hm1 : f.1 n + 1 ∈ Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1 :=
        ⟨⟨by omega, by omega⟩, hemp ⟨by omega, by omega⟩⟩
      have hne01 : f.1 n ≠ f.1 n + 1 := by omega
      have h2 : ({f.1 n, f.1 n + 1} : Set ℕ).ncard ≤
          (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard :=
        Set.ncard_le_ncard (Set.pair_subset hm0 hm1) ((Set.finite_Ico _ _).inter_of_left _)
      rw [Set.ncard_pair hne01] at h2
      omega
    obtain ⟨y, hyI, hy_notX⟩ := hcompl_nonempty
    simp only [Set.mem_Ico] at hyI
    have hyB : y ≤ B := hB y hy_notX
    omega
  have hψ : ψPlus X = ⟨X.1, X.2, hcoinf⟩ := by
    simp only [ψPlus, hcoinf, ↓reduceDIte]
  intro N
  obtain ⟨n, hnN, hn_card⟩ := hrel N
  dsimp only [toStrictMonoNat] at hn_card
  refine ⟨n, hnN, ?_⟩
  simpa only [lRelExists, hψ] using hn_card

/-- Corollary `\ref{lem:f1}`: $\mathfrak{d}(\mathbf{L}_\exists^0) = \mathfrak{b}$ and
$\mathfrak{b}(\mathbf{L}_\exists^0) = \mathfrak{d}$. -/
theorem corollary_lem_f1 :
    SetTheory.relDominatingNumber (lRelExists 0) = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber (lRelExists 0) = Cardinal.dominatingNumber := by
  have heq : SetTheory.RelTukeyEquiv (lRelExists 0) (rRelExists 1) :=
    ⟨lemma_rlEx0_le_1.trans lemma_rsL.1,
      lemma_rsL.2.trans (fact_basL_exists_mono (Nat.zero_le 1))⟩
  have h1 := corollary_a32 (k := 1) le_rfl
  have hunb0 : ∃ F : Set (BoundedStepStrictMono 0), SetTheory.IsRelUnbounded (lRelExists 0) F := by
    obtain ⟨ψMinus, _, hconn⟩ := heq.2
    obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelExists 1
    exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩
  have hdom0 : ∃ D : Set CoinfiniteNat, SetTheory.IsRelDominating (lRelExists 0) D := by
    obtain ⟨_, ψPlus, hconn⟩ := heq.1
    obtain ⟨D, hD⟩ := exists_isRelDominating_rRelExists 1
    exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩
  exact ⟨(heq.relDominatingNumber_eq hdom0 (exists_isRelDominating_rRelExists 1)).trans h1.1,
    (heq.relBoundingNumber_eq hunb0 (exists_isRelUnbounded_rRelExists 1)).trans h1.2⟩

/-- Corollary `\ref{a81}`: for any $k > 0$, $\mathfrak{d}(\mathbf{L}_\exists^k) = \mathfrak{b}$
and $\mathfrak{b}(\mathbf{L}_\exists^k) = \mathfrak{d}$. -/
theorem corollary_a81 {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.relDominatingNumber (lRelExists k) = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber (lRelExists k) = Cardinal.dominatingNumber := by
  have hle_0 : SetTheory.RelTukeyLe (lRelExists k) (lRelExists 0) :=
    fact_basL_exists_mono (Nat.zero_le k)
  have hR_le : SetTheory.RelTukeyLe (rRelExists k) (lRelExists k) :=
    fact_basL_r_le_l_exists k
  have h0 := corollary_lem_f1
  have hR := corollary_a32 hk
  have hunb_L : ∃ F : Set (BoundedStepStrictMono k), SetTheory.IsRelUnbounded (lRelExists k) F := by
    obtain ⟨ψMinus, _, hconn⟩ := hR_le
    obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelExists k
    exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩
  have hdom_L : ∃ D : Set CoinfiniteNat, SetTheory.IsRelDominating (lRelExists k) D := by
    obtain ⟨_, ψPlus, hconn⟩ := hle_0
    obtain ⟨_, ψPlus', hconn'⟩ := lemma_rlEx0_le_1.trans lemma_rsL.1
    obtain ⟨D, hD⟩ := exists_isRelDominating_rRelExists 1
    exact ⟨ψPlus '' (ψPlus' '' D), hconn.image_isRelDominating (hconn'.image_isRelDominating hD)⟩
  have hdom : SetTheory.relDominatingNumber (lRelExists k) = Cardinal.boundingNumber := by
    apply le_antisymm
    · have hdom0 : ∃ D : Set CoinfiniteNat, SetTheory.IsRelDominating (lRelExists 0) D := by
        obtain ⟨_, ψPlus', hconn'⟩ := lemma_rlEx0_le_1.trans lemma_rsL.1
        obtain ⟨D, hD⟩ := exists_isRelDominating_rRelExists 1
        exact ⟨ψPlus' '' D, hconn'.image_isRelDominating hD⟩
      exact h0.1 ▸ hle_0.relDominatingNumber_le hdom0
    · exact hR.1 ▸ hR_le.relDominatingNumber_le hdom_L
  have hbdd : SetTheory.relBoundingNumber (lRelExists k) = Cardinal.dominatingNumber := by
    apply le_antisymm
    · exact hR.2 ▸ hR_le.relBoundingNumber_le (exists_isRelUnbounded_rRelExists k)
    · exact h0.2 ▸ hle_0.relBoundingNumber_le hunb_L
  exact ⟨hdom, hbdd⟩

/-- Theorem `\ref{mthmfive}`: for every $k > 0$,
$\mathfrak{b}(\mathbf{L}_\forall^k) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{L}_\forall^k) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{L}_\exists^k) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{L}_\exists^k) = \mathfrak{b}$. -/
theorem mainTheorem_five {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.relBoundingNumber (lRelForall k) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (lRelForall k) = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber (lRelExists k) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (lRelExists k) = Cardinal.boundingNumber := by
  have hforall := corollary_a80 hk
  have hexists := corollary_a81 hk
  exact ⟨hforall.1, hforall.2, hexists.2, hexists.1⟩

/-- Existential part of Theorem `\ref{mthmfive}` for every $k \in \omega$ (including $k = 0$):
$\mathfrak{b}(\mathbf{L}_\exists^k) = \mathfrak{d}$ and
$\mathfrak{d}(\mathbf{L}_\exists^k) = \mathfrak{b}$. -/
theorem mainTheorem_five_exists (k : ℕ) :
    SetTheory.relBoundingNumber (lRelExists k) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (lRelExists k) = Cardinal.boundingNumber := by
  cases k with
  | zero => exact ⟨corollary_lem_f1.2, corollary_lem_f1.1⟩
  | succ m =>
    have h := corollary_a81 (k := m + 1) (Nat.succ_pos m)
    exact ⟨h.2, h.1⟩

end Papers.arxiv_2605_21215
