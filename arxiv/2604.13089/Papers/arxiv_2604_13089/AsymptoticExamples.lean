module

public import Papers.arxiv_2604_13089.NonstandardModel
public import Papers.arxiv_2604_13089.BranchSpaces

/-!
# Further Asymptotic Space Examples and Model Tree Spaces

This module continues Section 1 of Alexander Shnirelman's paper *On the Structure of Asymptotic
Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`), establishing:
- Example 3 (`main.tex:218`): the asymptotic space of $\{2^n \mid n \in \mathbb{N}\}$ is isometric
  to $\{0\} \cup \{c \cdot 2^k \mid k \in \mathbb{Z}\}$ for some $c \in [1/2, 1)$.
- Example 4 (`main.tex:220–225`): the asymptotic space of $\{2^{2^n} \mid n \in \mathbb{N}\}$ is
  either $\{0, c\}$ ($c > 0$) or $\{0\}$, with explicit ultrafilter/infinitesimal witnesses for both
  branches.
- The model tree spaces $\mathcal{C}$ (`ContinuousBranchPoint`, `MetricSpace`) and $\mathcal{D}$
  (`FiniteSupportBranchPoint`, `PseudoMetricSpace`, with quotient `FiniteSupportBranchSpace` and
  endpoint non-definiteness counterexample) (`main.tex:232–246`).

## Main declarations

- `Papers.«arxiv-2604.13089».example3_twoPow_isometryEquiv`: Example 3 (`main.tex:218`).
- `Papers.«arxiv-2604.13089».example4_twoPowTwoPow_dichotomy`,
  `Papers.«arxiv-2604.13089».example4_twoPowTwoPow_nonempty_pair_witness`,
  `Papers.«arxiv-2604.13089».example4_twoPowTwoPow_singleton_witness`: Example 4
  (`main.tex:220–225`).
- `Papers.«arxiv-2604.13089».ContinuousBranchPoint`,
  `Papers.«arxiv-2604.13089».FiniteSupportBranchPoint`,
  `Papers.«arxiv-2604.13089».FiniteSupportBranchSpace`,
  `Papers.«arxiv-2604.13089».finiteSupportBranchPoint_branchDist_eq_zero_ne`: model spaces
  $\mathcal{C}$ and $\mathcal{D}$ (`main.tex:232–246`).

## Source correspondence

- `main.tex`, Section 1: Example 3 (`main.tex:218`), Example 4
  (`main.tex:220–225`), and spaces $\mathcal{C}$ and $\mathcal{D}$ (`main.tex:232–246`).
-/

@[expose] public section

open Filter ArchimedeanClass
open scoped Topology

namespace Papers.arxiv_2604_13089

/-- **Example 3** (`main.tex:218`): For
$\mathcal{X} = \{2^n \mid n \in \mathbb{N}\} \subset \mathbb{R}$, for every ultrafilter
$\mathcal{U}$ and positive infinitesimal $\varepsilon \in {}^*\mathbb{R}$, there exists
$c \in [1/2, 1)$ such that $\mathcal{X}_0$ is isometric to
$\{0\} \cup \{c \cdot 2^k \mid k \in \mathbb{Z}\}$. -/
theorem example3_twoPow_isometryEquiv {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    ∃ c ∈ Set.Ico (1 / 2 : ℝ) 1,
      Nonempty (AsymptoticSpace U
          (⟨1, 0, pow_zero 2⟩ : Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)) hε.le ≃ᵢ
        ({0} ∪ Set.range (fun k : ℤ ↦ c * (2 : ℝ) ^ k) : Set ℝ)) := by
  let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)
  let O : X := ⟨1, 0, pow_zero 2⟩
  obtain ⟨fe, hfe_eq⟩ := Quot.exists_rep ε
  have hfe_pos : ∀ᶠ i in (U : Filter ι), 0 < fe i := by
    rw [← hfe_eq] at hε; exact Filter.Germ.coe_lt.mp hε
  have hfe_lt1 : ∀ᶠ i in (U : Filter ι), fe i < 1 := by
    have hlt := lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf zero_lt_one
    rw [← hfe_eq] at hlt
    exact Filter.Germ.coe_lt.mp hlt
  have hex_n (e : ℝ) (he0 : 0 < e) (he1 : e < 1) :
      ∃ n : ℕ, 1 / 2 ≤ e * (2 : ℝ) ^ n ∧ e * (2 : ℝ) ^ n < 1 := by
    obtain ⟨m, hm⟩ := exists_nat_gt e⁻¹
    have hpow_gt : e⁻¹ < (2 : ℝ) ^ m := hm.trans (by exact_mod_cast Nat.lt_two_pow_self)
    have h1 : 1 < e * (2 : ℝ) ^ m := by
      have := mul_lt_mul_of_pos_left hpow_gt he0
      rwa [mul_inv_cancel₀ he0.ne'] at this
    clear hm hpow_gt
    induction m with
    | zero => simp at h1; linarith
    | succ k ih =>
      rcases lt_or_ge (e * (2 : ℝ) ^ k) 1 with hk | hk
      · refine ⟨k, ?_, hk⟩
        rw [pow_succ] at h1
        linarith
      · rcases eq_or_lt_of_le hk with heq | hlt
        · cases k with
          | zero => simp at heq; linarith
          | succ k' =>
            refine ⟨k', ?_, ?_⟩
            · rw [pow_succ] at heq; linarith
            · rw [pow_succ] at heq; linarith
        · exact ih hlt
  choose n hn_lo hn_hi using fun i (hi : 0 < fe i ∧ fe i < 1) ↦ hex_n (fe i) hi.1 hi.2
  let nSeq : ι → ℕ := fun i ↦ if hi : 0 < fe i ∧ fe i < 1 then n i hi else 0
  let u : Filter.Germ (U : Filter ι) ℝ :=
    (fun i ↦ fe i * (2 : ℝ) ^ (nSeq i) : Filter.Germ (U : Filter ι) ℝ)
  have hu_lo : ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) ≤ u :=
    Filter.Germ.coe_le.mpr ((hfe_pos.and hfe_lt1).mono fun i hi ↦ by
      dsimp [u, nSeq]; rw [dite_eq_left hi]; exact hn_lo i hi)
  have hu_hi : u ≤ (1 : Filter.Germ (U : Filter ι) ℝ) :=
    Filter.Germ.coe_le.mpr ((hfe_pos.and hfe_lt1).mono fun i hi ↦ by
      dsimp [u, nSeq]; rw [dite_eq_left hi]; exact (hn_hi i hi).le)
  have hu_fin : 0 ≤ ArchimedeanClass.mk u := by
    have h12_nn :
        (0 : Filter.Germ (U : Filter ι) ℝ) ≤ ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) :=
      Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by norm_num)
    have hu_nn : (0 : Filter.Germ (U : Filter ι) ℝ) ≤ u := h12_nn.trans hu_lo
    exact (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1).trans
      (mk_antitoneOn (a := u) (b := (1 : Filter.Germ (U : Filter ι) ℝ))
        hu_nn (zero_le_one : (0 : Filter.Germ (U : Filter ι) ℝ) ≤ 1) hu_hi)
  let c₀ : ℝ := stdPart u
  have hc₀_lo : 1 / 2 ≤ c₀ := by
    have := stdPart_monotoneOn
      (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) (1 / 2)) hu_fin hu_lo
    rwa [stdPart_map_real (germRealOrderRingHom U)] at this
  have hc₀_hi : c₀ ≤ 1 := by
    have := stdPart_monotoneOn
      hu_fin (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1) hu_hi
    rwa [stdPart_map_real (germRealOrderRingHom U)] at this
  let c : ℝ := if c₀ < 1 then c₀ else 1 / 2
  let m₀ : ℤ := if c₀ < 1 then 0 else 1
  have hc_mem : c ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    dsimp [c]
    split_ifs with hlt
    · exact ⟨hc₀_lo, hlt⟩
    · exact ⟨le_rfl, by norm_num⟩
  have hc₀_eq : c₀ = c * (2 : ℝ) ^ m₀ := by
    dsimp [c, m₀]
    split_ifs with hlt
    · simp
    · have : c₀ = 1 := le_antisymm hc₀_hi (not_lt.mp hlt)
      rw [this]; norm_num
  refine ⟨c, hc_mem, ⟨?_⟩⟩
  let S : Set ℝ := {0} ∪ Set.range (fun k : ℤ ↦ c * (2 : ℝ) ^ k)
  have hval_fin (y : FiniteGalaxy U O ε) :
      0 ≤ ArchimedeanClass.mk (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1) := by
    have hle : |ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| ≤
        rescaledStarDist U ε (↑O) y.1 + ↑(1 : ℝ) := by
      rw [abs_mul, abs_of_pos hε]
      have hlhs_eq : ε * |Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| =
          (↑fe : Filter.Germ (U : Filter ι) ℝ) * |Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| :=
        congrArg (· * _) hfe_eq.symm
      have hrhs_eq : rescaledStarDist U ε (↑O) y.1 + ↑(1 : ℝ) =
          rescaledStarDist U (↑fe) (↑O) y.1 + ↑(1 : ℝ) :=
        congrArg (fun a ↦ a * starDist U (↑O) y.1 + ↑(1 : ℝ)) hfe_eq.symm
      rw [hlhs_eq, hrhs_eq, rescaledStarDist_def, starDist_def]
      refine Filter.Germ.inductionOn y.1 fun fy ↦ Filter.Germ.coe_le.mpr ?_
      refine (hfe_pos.and hfe_lt1).mono fun i ⟨hpos, h1⟩ ↦ ?_
      change fe i * |(fy i : ℝ)| ≤ fe i * dist O (fy i) + 1
      rw [Subtype.dist_eq, Real.dist_eq]
      obtain ⟨k, hk⟩ := (fy i).2
      have hpos_val : 0 ≤ ((fy i : X) : ℝ) := by rw [← hk]; positivity
      rw [abs_of_nonneg hpos_val]
      have h1_val : (O : ℝ) = 1 := rfl
      rw [h1_val]
      rcases le_total 1 ((fy i : X) : ℝ) with hge | hlt
      · rw [abs_sub_comm 1 _, abs_of_nonneg (sub_nonneg.mpr hge)]
        nlinarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hlt)]
        nlinarith
    have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑O) y.1 + ↑(1 : ℝ) :=
      add_nonneg (mul_nonneg hε.le (starDist_nonneg U _ _))
        (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ zero_le_one))
    have hfin_rhs : 0 ≤ ArchimedeanClass.mk
        (rescaledStarDist U ε (↑O) y.1 + ↑(1 : ℝ)) :=
      le_trans (le_min y.2 (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1))
        (min_le_mk_add _ _)
    rw [← mk_abs (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1)]
    exact hfin_rhs.trans (mk_antitoneOn (abs_nonneg _) hrhs_nn hle)
  have hmem_S (y : FiniteGalaxy U O ε) :
      stdPart (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1) ∈ S := by
    obtain ⟨fy, hfy_eq⟩ := Quot.exists_rep y.1
    choose p hp using fun i ↦ (fy i).2
    have hprod_eq :
        ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy : Filter.Germ (U : Filter ι) X) =
        u * ((fun i ↦ (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ)) : Filter.Germ (U : Filter ι) ℝ)) := by
      rw [← hfe_eq]
      refine Filter.Germ.coe_eq.mpr (hfe_pos.mono fun i _ ↦ ?_)
      change fe i * ((fy i : X) : ℝ) =
        (fe i * (2 : ℝ) ^ nSeq i) * (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ))
      rw [← hp i]
      dsimp only
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 2
      omega
    obtain ⟨M, hM⟩ := exists_int_gt_of_mk_nonneg (hval_fin y)
    have hM_ev : ∀ᶠ i in (U : Filter ι), fe i * ((fy i : X) : ℝ) ≤ (M : ℝ) := by
      have hfe_rep : (↑fe : Filter.Germ (U : Filter ι) ℝ) = ε := hfe_eq
      have hfy_rep : (↑fy : Filter.Germ (U : Filter ι) X) = y.1 := hfy_eq
      have hM' : ↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy : Filter.Germ (U : Filter ι) X) <
          (germRealOrderRingHom U) M := by
        rwa [hfe_rep, hfy_rep]
      refine (Filter.Germ.coe_lt.mp hM').mono fun i hm ↦ ?_
      change fe i * ((fy i : X) : ℝ) < (M : ℝ) at hm
      exact hm.le
    have hdiff_ub : ∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) ≤ M + 1 := by
      refine ((hfe_pos.and hfe_lt1).and hM_ev).mono fun i ⟨hi, hm⟩ ↦ ?_
      rw [← hp i] at hm
      dsimp only at hm
      have hlo : 1 / 2 ≤ fe i * (2 : ℝ) ^ nSeq i := by
        dsimp [nSeq]; rw [dite_eq_left hi]; exact hn_lo i hi
      by_contra hnot
      push Not at hnot
      have hM_nn : 0 ≤ M := by
        by_contra hM_neg
        push Not at hM_neg
        have hpos_prod : 0 < fe i * (2 : ℝ) ^ p i := mul_pos hi.1 (pow_pos (by norm_num) (p i))
        have hM_lt0 : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM_neg
        linarith
      have hge_M : Int.toNat M + 1 ≤ p i - nSeq i := by omega
      have hpow_ge : (2 : ℝ) ^ (Int.toNat M + 1) ≤ (2 : ℝ) ^ (p i - nSeq i) :=
        pow_le_pow_right₀ (by norm_num) hge_M
      have hsplit : (2 : ℝ) ^ p i = (2 : ℝ) ^ nSeq i * (2 : ℝ) ^ (p i - nSeq i) := by
        rw [← pow_add]; congr 1; omega
      have h2M : (Int.toNat M : ℝ) + 1 ≤ (2 : ℝ) ^ Int.toNat M := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Int.toNat M))
      have hpow_succ : (2 : ℝ) ^ (Int.toNat M + 1) = 2 * (2 : ℝ) ^ Int.toNat M := by
        rw [pow_succ]; ring
      have hM_cast : (Int.toNat M : ℝ) = (M : ℝ) :=
        Int.cast_natCast (R := ℝ) _ ▸ congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hM_nn)
      rw [hsplit] at hm
      have hprod1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (Int.toNat M + 1) ≤
          (fe i * (2 : ℝ) ^ nSeq i) * (2 : ℝ) ^ (p i - nSeq i) :=
        mul_le_mul hlo hpow_ge (by positivity) (by positivity)
      rw [mul_assoc] at hprod1
      linarith
    rcases Classical.em (∀ K : ℤ, ∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) ≤ K) with
      hall | hex
    · left
      rw [Set.mem_singleton_iff, stdPart_eq_zero]
      refine ne_of_gt (lt_of_not_ge fun hge ↦ ?_)
      have hprod_nn : 0 ≤ ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1 := by
        rw [← hfy_eq, ← hfe_eq]
        refine Filter.Germ.coe_le.mpr (hfe_pos.mono fun i hpos ↦ ?_)
        change 0 ≤ fe i * ((fy i : X) : ℝ)
        rw [← hp i]; positivity
      have hpos_st : 0 < stdPart (ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1) :=
        lt_of_le_of_ne (stdPart_nonneg hprod_nn)
          (fun h0 ↦ absurd (le_antisymm hge (hval_fin y)) (stdPart_eq_zero.mp h0.symm))
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / stdPart (ε *
        Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1))
      have hev := (hall (-(N : ℤ) - 1)).and (hfe_pos.and hfe_lt1)
      have hle_const : ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1 ≤
          ↑((2 : ℝ) ^ (-(N : ℤ) - 1)) := by
        rw [← hfy_eq, ← hfe_eq]
        refine Filter.Germ.coe_le.mpr (hev.mono fun i ⟨hpk, hi⟩ ↦ ?_)
        change fe i * ((fy i : X) : ℝ) ≤ (2 : ℝ) ^ (-(N : ℤ) - 1)
        rw [← hp i]
        dsimp only
        have hhi : fe i * (2 : ℝ) ^ nSeq i < 1 := by
          dsimp [nSeq]; rw [dite_eq_left hi]; exact hn_hi i hi
        have hsplit : (2 : ℝ) ^ (p i : ℤ) =
            (2 : ℝ) ^ (nSeq i : ℤ) * (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; ring_nf
        have hz1 : ((2 : ℝ) ^ p i) = (2 : ℝ) ^ (p i : ℤ) := (zpow_natCast _ _).symm
        have hz2 : ((2 : ℝ) ^ nSeq i) = (2 : ℝ) ^ (nSeq i : ℤ) := (zpow_natCast _ _).symm
        rw [hz1, hsplit, ← hz2, ← mul_assoc]
        have hzpow_le : (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ) - 1) :=
          zpow_le_zpow_right₀ (by norm_num) hpk
        have hpos_z : 0 < (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ)) := zpow_pos (by norm_num) _
        nlinarith
      have hst_le := stdPart_monotoneOn (hval_fin y)
        (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _) hle_const
      rw [stdPart_map_real (germRealOrderRingHom U)] at hst_le
      have h2N : (2 : ℝ) ^ (-(N : ℤ) - 1) < stdPart (ε *
          Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1) := by
        have hpowN : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
        have hdiv : 2 / stdPart (ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1) < (2 : ℝ) ^ N :=
          hN.trans_le hpowN
        rw [div_lt_iff₀ hpos_st] at hdiv
        have hz_eq : (2 : ℝ) ^ (-(N : ℤ) - 1) = ((2 : ℝ) ^ N * 2)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast,
            show (2 : ℝ) ^ (-1 : ℤ) = 2⁻¹ by norm_num, mul_inv]
        rw [hz_eq] at hst_le
        have hmul1 : ((2 : ℝ) ^ N * 2) * stdPart (ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1) ≤
            1 := by
          have := mul_le_mul_of_nonneg_left hst_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N * 2)
          rwa [mul_inv_cancel₀ (by positivity)] at this
        linarith
      linarith
    · push Not at hex
      obtain ⟨K, hK⟩ := hex
      have hfin_set : (Set.Ioc K (M + 1)).Finite := Set.finite_Ioc K (M + 1)
      have hmem_union : ∀ᶠ i in (U : Filter ι),
          (p i : ℤ) - (nSeq i : ℤ) ∈ hfin_set.toFinset := by
        refine (hK.and hdiff_ub).mono fun i ⟨h1, h2⟩ ↦ ?_
        rw [Set.Finite.mem_toFinset]
        exact ⟨h1, h2⟩
      have hex_mem : ∀ (FS : Finset ℤ),
          (∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) ∈ FS) →
          ∃ d ∈ FS, ∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) = d := by
        intro FS
        induction FS using Finset.induction_on with
        | empty =>
          intro hemp
          have : ∀ᶠ _ : ι in (U : Filter ι), False := hemp.mono fun _ h ↦ by simp at h
          exact absurd this (Filter.empty_notMem _)
        | @insert a s ha ih =>
          intro hins
          have hor : (∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) = a) ∨
              (∀ᶠ i in (U : Filter ι), (p i : ℤ) - (nSeq i : ℤ) ∈ s) :=
            Ultrafilter.eventually_or.mp (hins.mono fun i hi ↦ Finset.mem_insert.mp hi)
          rcases hor with h_eq | h_mem
          · exact ⟨a, Finset.mem_insert_self a s, h_eq⟩
          · obtain ⟨d, hd_mem, hd_ev⟩ := ih h_mem
            exact ⟨d, Finset.mem_insert_of_mem hd_mem, hd_ev⟩
      obtain ⟨d, _, hd_ev⟩ := hex_mem hfin_set.toFinset hmem_union
      right
      refine ⟨d + m₀, ?_⟩
      have h2d_eq :
          ((fun i ↦ (2 : ℝ) ^ ((p i : ℤ) - (nSeq i : ℤ)) : Filter.Germ (U : Filter ι) ℝ)) =
          (germRealOrderRingHom U) ((2 : ℝ) ^ d) :=
        Filter.Germ.coe_eq.mpr (hd_ev.mono fun i hdi ↦ by dsimp at hdi ⊢; rw [hdi])
      have hy_germ : ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1 =
          ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy : Filter.Germ (U : Filter ι) X) :=
        congrArg (fun g ↦ ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) g) hfy_eq.symm
      rw [hy_germ, hprod_eq, h2d_eq,
        stdPart_mul hu_fin (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _),
        stdPart_map_real (germRealOrderRingHom U)]
      change c * (2 : ℝ) ^ (d + m₀) = c₀ * (2 : ℝ) ^ d
      rw [hc₀_eq, mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2
      ring
  let toS : FiniteGalaxy U O ε → S := fun y ↦
    ⟨stdPart (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1), hmem_S y⟩
  have hdist_toS (x y : FiniteGalaxy U O ε) :
      dist (toS x) (toS y) = stdPart (rescaledStarDist U ε x.1 y.1) := by
    rw [Subtype.dist_eq, Real.dist_eq, ← stdPart_sub (hval_fin x) (hval_fin y)]
    have habs :
        |ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) x.1 -
          ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| =
        rescaledStarDist U ε x.1 y.1 := by
      rw [← mul_sub, abs_mul, abs_of_pos hε]
      rw [rescaledStarDist_def, starDist_def]
      congr 1
      refine Filter.Germ.inductionOn₂ x.1 y.1 fun fx fy ↦
        Filter.Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
      change |((fx i : X) : ℝ) - ((fy i : X) : ℝ)| = dist (fx i) (fy i)
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [← stdPart_abs_of_fin, habs]
  let fwd : AsymptoticSpace U O hε.le → S :=
    AsymptoticSpace.lift U hε.le toS fun x y hxy ↦ by
      rw [← dist_eq_zero, hdist_toS, hxy]
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    induction a using AsymptoticSpace.ind U hε.le with | mk x =>
    induction b using AsymptoticSpace.ind U hε.le with | mk y =>
    dsimp [fwd]
    rw [AsymptoticSpace.lift_mk, AsymptoticSpace.lift_mk, AsymptoticSpace.dist_mk]
    exact hdist_toS x y
  have hsurj : Function.Surjective fwd := by
    rintro ⟨s, hs⟩
    rcases hs with rfl | ⟨k, rfl⟩
    · refine ⟨AsymptoticSpace.mk U hε.le ⟨↑O, by simp [rescaledStarDist_def, starDist_self]⟩, ?_⟩
      dsimp [fwd]
      rw [AsymptoticSpace.lift_mk]
      apply Subtype.ext
      change stdPart (ε * 1) = 0
      rw [mul_one]
      exact stdPart_eq_zero.mpr hε_inf.ne'
    · have hn_large : ∀ᶠ i in (U : Filter ι), 0 ≤ (nSeq i : ℤ) + k - m₀ := by
        obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 0 ≤ (N₀ : ℤ) + k - m₀ :=
          ⟨Int.toNat (max 0 (m₀ - k)), by omega⟩
        have hlt_pow : ε < ↑((1 / 2 : ℝ) ^ (N₀ + 1)) :=
          lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf (by positivity)
        rw [← hfe_eq] at hlt_pow
        refine ((hfe_pos.and hfe_lt1).and (Filter.Germ.coe_lt.mp hlt_pow)).mono fun i ⟨hi, hlt⟩ ↦ ?_
        have hlo : 1 / 2 ≤ fe i * (2 : ℝ) ^ nSeq i := by
          dsimp [nSeq]; rw [dite_eq_left hi]; exact hn_lo i hi
        have hge : N₀ ≤ nSeq i := by
          by_contra hlt_n
          push Not at hlt_n
          have hpow_le : (2 : ℝ) ^ nSeq i ≤ (2 : ℝ) ^ N₀ :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h1 : fe i * (2 : ℝ) ^ nSeq i < (1 / 2 : ℝ) ^ (N₀ + 1) * (2 : ℝ) ^ N₀ := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (nSeq i)]
          have h2 : (1 / 2 : ℝ) ^ (N₀ + 1) * (2 : ℝ) ^ N₀ = 1 / 2 := by
            rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ N₀) (1 / 2), mul_assoc, ← mul_pow]
            norm_num
          linarith
        omega
      let fy : ι → X := fun i ↦ ⟨(2 : ℝ) ^ Int.toNat ((nSeq i : ℤ) + k - m₀), _, rfl⟩
      have hprod_k :
          ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) (fy : Filter.Germ (U : Filter ι) X) =
          u * (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀)) := by
        rw [← hfe_eq]
        refine Filter.Germ.coe_eq.mpr (hn_large.mono fun i hni ↦ ?_)
        change fe i * ((fy i : X) : ℝ) = (fe i * (2 : ℝ) ^ nSeq i) * (2 : ℝ) ^ (k - m₀)
        have hcast : (Int.toNat ((nSeq i : ℤ) + k - m₀) : ℤ) = (nSeq i : ℤ) + k - m₀ :=
          Int.toNat_of_nonneg hni
        dsimp [fy]
        rw [mul_assoc, ← zpow_natCast, hcast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 2
        ring
      have hgal : 0 ≤ ArchimedeanClass.mk
          (rescaledStarDist U ε (↑O) (fy : Filter.Germ (U : Filter ι) X)) := by
        have hle : rescaledStarDist U ε (↑O) (fy : Filter.Germ (U : Filter ι) X) ≤
            u * (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀)) +
              (germRealOrderRingHom U) (1 : ℝ) := by
          rw [← hprod_k]
          rw [rescaledStarDist_def, starDist_def]
          have hfe_rep : ε = (↑fe : Filter.Germ (U : Filter ι) ℝ) := hfe_eq.symm
          conv_lhs => rw [hfe_rep]
          conv_rhs => rw [hfe_rep]
          refine Filter.Germ.coe_le.mpr ((hfe_pos.and hfe_lt1).mono fun i ⟨hpos, h1⟩ ↦ ?_)
          change fe i * dist O (fy i) ≤ fe i * ((fy i : X) : ℝ) + 1
          rw [Subtype.dist_eq, Real.dist_eq]
          have h1_val : (O : ℝ) = 1 := rfl
          rw [h1_val]
          have hnn : 0 ≤ ((fy i : X) : ℝ) := by dsimp [fy]; positivity
          rcases le_total 1 ((fy i : X) : ℝ) with hge | hlt
          · rw [abs_sub_comm 1 _, abs_of_nonneg (sub_nonneg.mpr hge)]
            nlinarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hlt)]
            nlinarith
        have hrhs_nn : 0 ≤ u * (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀)) +
            (germRealOrderRingHom U) (1 : ℝ) := by
          have hu_nn : 0 ≤ u := by
            have h12 : (0 : Filter.Germ (U : Filter ι) ℝ) ≤ ↑(1 / 2 : ℝ) :=
              Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by norm_num)
            exact h12.trans hu_lo
          have h2_nn : (0 : Filter.Germ (U : Filter ι) ℝ) ≤
              (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀)) :=
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by positivity)
          have h1_nn : (0 : Filter.Germ (U : Filter ι) ℝ) ≤ (germRealOrderRingHom U) (1 : ℝ) :=
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ zero_le_one)
          exact add_nonneg (mul_nonneg hu_nn h2_nn) h1_nn
        have hfin_rhs : 0 ≤ ArchimedeanClass.mk
            (u * (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀)) +
              (germRealOrderRingHom U) (1 : ℝ)) := by
          have hm1 := mk_map_nonneg_of_archimedean (germRealOrderRingHom U) ((2 : ℝ) ^ (k - m₀))
          have hm2 := mk_map_nonneg_of_archimedean (germRealOrderRingHom U) (1 : ℝ)
          exact le_trans (le_min (add_nonneg hu_fin hm1) hm2) (min_le_mk_add _ _)
        exact hfin_rhs.trans (mk_antitoneOn (mul_nonneg hε.le (starDist_nonneg U _ _)) hrhs_nn hle)
      refine ⟨AsymptoticSpace.mk U hε.le ⟨(fy : Filter.Germ (U : Filter ι) X), hgal⟩, ?_⟩
      dsimp [fwd]
      rw [AsymptoticSpace.lift_mk]
      apply Subtype.ext
      change stdPart (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ))
          (fy : Filter.Germ (U : Filter ι) X)) = c * (2 : ℝ) ^ k
      rw [hprod_k, stdPart_mul hu_fin (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _),
        stdPart_map_real (germRealOrderRingHom U)]
      change c₀ * (2 : ℝ) ^ (k - m₀) = c * (2 : ℝ) ^ k
      rw [hc₀_eq, mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2
      ring
  let e := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hsurj⟩
  exact IsometryEquiv.mk e hfwd_isom

/-- **Example 4** (`main.tex:220–225`): For $\mathcal{X} = \{2^{2^n} \mid n \in \mathbb{N}\}$,
for every ultrafilter $\mathcal{U}$ and positive infinitesimal $\varepsilon \in {}^*\mathbb{R}$,
either (1) there exists $c > 0$ such that $\mathcal{X}_0 \simeq_i \{0, c\}$, or
(2) $\mathcal{X}_0 \simeq_i \{0\}$. -/
theorem example4_twoPowTwoPow_dichotomy {ι : Type*} (U : Ultrafilter ι)
    {ε : Filter.Germ (U : Filter ι) ℝ} (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n))
    let O : X := ⟨2, 0, by norm_num⟩
    (∃ c : ℝ, 0 < c ∧ Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0, c} : Set ℝ))) ∨
      Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0} : Set ℝ)) := by
  intro X O
  obtain ⟨fe, hfe_eq⟩ := Quot.exists_rep ε
  have hfe_pos : ∀ᶠ i in (U : Filter ι), 0 < fe i := by
    rw [← hfe_eq] at hε; exact Filter.Germ.coe_lt.mp hε
  have hfe_lt1 : ∀ᶠ i in (U : Filter ι), fe i < 1 := by
    have hlt := lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf zero_lt_one
    rw [← hfe_eq] at hlt
    exact Filter.Germ.coe_lt.mp hlt
  have hval_fin (y : FiniteGalaxy U O ε) :
      0 ≤ ArchimedeanClass.mk (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1) := by
    have hle : |ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| ≤
        rescaledStarDist U ε (↑O) y.1 + ↑(2 : ℝ) := by
      rw [abs_mul, abs_of_pos hε]
      have hlhs_eq : ε * |Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| =
          (↑fe : Filter.Germ (U : Filter ι) ℝ) * |Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| :=
        congrArg (· * _) hfe_eq.symm
      have hrhs_eq : rescaledStarDist U ε (↑O) y.1 + ↑(2 : ℝ) =
          rescaledStarDist U (↑fe) (↑O) y.1 + ↑(2 : ℝ) :=
        congrArg (fun a ↦ a * starDist U (↑O) y.1 + ↑(2 : ℝ)) hfe_eq.symm
      rw [hlhs_eq, hrhs_eq]
      rw [rescaledStarDist_def, starDist_def]
      refine Filter.Germ.inductionOn y.1 fun fy ↦ Filter.Germ.coe_le.mpr ?_
      refine (hfe_pos.and hfe_lt1).mono fun i ⟨hpos, h1⟩ ↦ ?_
      change fe i * |(fy i : ℝ)| ≤ fe i * dist O (fy i) + 2
      rw [Subtype.dist_eq, Real.dist_eq]
      obtain ⟨k, hk⟩ := (fy i).2
      have hpos_val : 0 ≤ ((fy i : X) : ℝ) := by rw [← hk]; positivity
      rw [abs_of_nonneg hpos_val]
      have hO_val : (O : ℝ) = 2 := rfl
      rw [hO_val]
      rcases le_total 2 ((fy i : X) : ℝ) with hge | hlt
      · rw [abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr hge)]; nlinarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hlt)]; nlinarith
    have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑O) y.1 + ↑(2 : ℝ) :=
      add_nonneg (mul_nonneg hε.le (starDist_nonneg U _ _))
        (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by norm_num))
    have hfin_rhs : 0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε (↑O) y.1 + ↑(2 : ℝ)) :=
      le_trans (le_min y.2 (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 2))
        (min_le_mk_add _ _)
    rw [← mk_abs (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1)]
    exact hfin_rhs.trans (mk_antitoneOn (abs_nonneg _) hrhs_nn hle)
  let valSt (y : FiniteGalaxy U O ε) : ℝ :=
    stdPart (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1)
  have hprod_rep (z : FiniteGalaxy U O ε) (fz : ι → X)
      (hfz : (fz : Filter.Germ (U : Filter ι) X) = z.1) :
      (↑fe : Filter.Germ (U : Filter ι) ℝ) *
        Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fz : Filter.Germ (U : Filter ι) X) =
      ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) z.1 := by
    congr 1
    exact congrArg (Filter.Germ.map fun q : X ↦ (q : ℝ)) hfz
  have hvalSt_nonneg (y : FiniteGalaxy U O ε) : 0 ≤ valSt y := by
    refine stdPart_nonneg ?_
    have hmul_eq : ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1 =
        (↑fe : Filter.Germ (U : Filter ι) ℝ) * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1 :=
      congrArg (· * _) hfe_eq.symm
    rw [hmul_eq]
    refine Filter.Germ.inductionOn y.1 fun fy ↦
      Filter.Germ.coe_le.mpr (hfe_pos.mono fun i hpos ↦ ?_)
    change 0 ≤ fe i * ((fy i : X) : ℝ)
    obtain ⟨k, hk⟩ := (fy i).2
    rw [← hk]; positivity
  rcases Classical.em (∃ y : FiniteGalaxy U O ε, 0 < valSt y) with ⟨y₀, hy₀⟩ | hall0
  · left
    refine ⟨valSt y₀, hy₀, ?_⟩
    obtain ⟨fy₀, hy₀_eq⟩ := Quot.exists_rep y₀.1
    choose p₀ hp₀ using fun i ↦ (fy₀ i).2
    have hmem_pair (y : FiniteGalaxy U O ε) : valSt y ∈ ({0, valSt y₀} : Set ℝ) := by
      obtain ⟨fy, hy_eq⟩ := Quot.exists_rep y.1
      choose p hp using fun i ↦ (fy i).2
      have htrich :
          (∀ᶠ i in (U : Filter ι), p i < p₀ i) ∨
          (∀ᶠ i in (U : Filter ι), p i = p₀ i) ∨
          (∀ᶠ i in (U : Filter ι), p₀ i < p i) := by
        rcases Ultrafilter.eventually_or.mp
            (Eventually.of_forall fun i ↦ lt_trichotomy (p i) (p₀ i)) with
          h1 | h2
        · exact Or.inl h1
        · rcases Ultrafilter.eventually_or.mp h2 with h2a | h2b
          · exact Or.inr (Or.inl h2a)
          · exact Or.inr (Or.inr h2b)
      rcases htrich with hlt | heq | hgt
      · left
        have h0_le : 0 ≤ valSt y := hvalSt_nonneg y
        have hle_0 : valSt y ≤ 0 := by
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          rw [zero_add]
          obtain ⟨K, hK⟩ := exists_nat_gt ((valSt y₀ + 1) / δ)
          have hp₀_large : ∀ᶠ i in (U : Filter ι), K + 1 ≤ p₀ i := by
            have hlt_small : ε < ↑(valSt y₀ / (2 : ℝ) ^ (2 ^ (K + 1) + 1)) :=
              lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf (by positivity)
            rw [← hfe_eq] at hlt_small
            have hy₀_gt : ↑(valSt y₀ / 2) < ↑fe * Filter.Germ.map
                (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X) := by
              by_contra hnot
              push Not at hnot
              have hfin_lhs : 0 ≤ ArchimedeanClass.mk (↑fe * Filter.Germ.map
                  (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X)) := by
                rw [hprod_rep y₀ fy₀ hy₀_eq]; exact hval_fin y₀
              have hle := stdPart_monotoneOn hfin_lhs
                (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _) hnot
              rw [stdPart_map_real (germRealOrderRingHom U)] at hle
              have hval_eq : stdPart (↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ))
                  (fy₀ : Filter.Germ (U : Filter ι) X)) = valSt y₀ :=
                congrArg stdPart (hprod_rep y₀ fy₀ hy₀_eq)
              linarith
            refine ((Filter.Germ.coe_lt.mp hlt_small).and
              ((Filter.Germ.coe_lt.mp hy₀_gt).and hfe_pos)).mono fun i ⟨hs1, hs2, hpos⟩ ↦ ?_
            change valSt y₀ / 2 < fe i * ((fy₀ i : X) : ℝ) at hs2
            rw [← hp₀ i] at hs2
            dsimp only at hs2
            by_contra hnot_k
            push Not at hnot_k
            have hpow_le : (2 : ℝ) ^ (2 ^ p₀ i) ≤ (2 : ℝ) ^ (2 ^ (K + 1)) :=
              pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
            have h1 : fe i * (2 : ℝ) ^ (2 ^ p₀ i) <
                (valSt y₀ / (2 : ℝ) ^ (2 ^ (K + 1) + 1)) * (2 : ℝ) ^ (2 ^ (K + 1)) := by
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 ^ p₀ i)]
            have h2 : (valSt y₀ / (2 : ℝ) ^ (2 ^ (K + 1) + 1)) * (2 : ℝ) ^ (2 ^ (K + 1)) =
                valSt y₀ / 2 := by
              rw [pow_succ]; field_simp
            linarith
          have hy_le :
              ↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy : Filter.Germ (U : Filter ι) X) ≤
              ↑(valSt y₀ + 1) * ↑((1 / 2 : ℝ) ^ K) := by
            have hy₀_lt :
                ↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X) <
                ↑(valSt y₀ + 1) := by
              by_contra hnot
              push Not at hnot
              have hfin_rhs : 0 ≤ ArchimedeanClass.mk (↑fe * Filter.Germ.map
                  (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X)) := by
                rw [hprod_rep y₀ fy₀ hy₀_eq]; exact hval_fin y₀
              have hle := stdPart_monotoneOn
                (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _) hfin_rhs hnot
              rw [stdPart_map_real (germRealOrderRingHom U)] at hle
              have hval_eq : stdPart (↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ))
                  (fy₀ : Filter.Germ (U : Filter ι) X)) = valSt y₀ :=
                congrArg stdPart (hprod_rep y₀ fy₀ hy₀_eq)
              linarith
            refine Filter.Germ.coe_le.mpr
              ((hlt.and (hp₀_large.and ((Filter.Germ.coe_lt.mp hy₀_lt).and hfe_pos))).mono
                fun i ⟨hpi, hpK, hy0i, hpos⟩ ↦ ?_)
            change fe i * ((fy₀ i : X) : ℝ) < valSt y₀ + 1 at hy0i
            change fe i * ((fy i : X) : ℝ) ≤ (valSt y₀ + 1) * (1 / 2 : ℝ) ^ K
            rw [← hp i]
            rw [← hp₀ i] at hy0i
            dsimp only at hy0i ⊢
            have h2p : 2 ^ p i + K ≤ 2 ^ p₀ i := by
              have hp0_ge1 : 1 ≤ p₀ i := by omega
              have h1 : 2 ^ p i ≤ 2 ^ (p₀ i - 1) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 : K ≤ 2 ^ (p₀ i - 1) :=
                Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              have h3 : 2 ^ (p₀ i - 1) + 2 ^ (p₀ i - 1) = 2 ^ p₀ i := by
                conv_rhs => rw [← Nat.sub_add_cancel hp0_ge1, pow_succ]
                omega
              omega
            have hpow_mul : (2 : ℝ) ^ (2 ^ p i) * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 ^ p₀ i) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) h2p
            have h1_le : fe i * (2 : ℝ) ^ (2 ^ p i) ≤
                (fe i * (2 : ℝ) ^ (2 ^ p₀ i)) * (1 / 2 : ℝ) ^ K := by
              have hinv : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by
                rw [one_div, inv_pow]
              rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by norm_num) K), mul_assoc]
              exact mul_le_mul_of_nonneg_left hpow_mul hpos.le
            exact h1_le.trans (mul_le_mul_of_nonneg_right hy0i.le (by positivity))
          have hfin_y : 0 ≤ ArchimedeanClass.mk (↑fe * Filter.Germ.map
              (fun q : X ↦ (q : ℝ)) (fy : Filter.Germ (U : Filter ι) X)) := by
            rw [hprod_rep y fy hy_eq]; exact hval_fin y
          have hst := stdPart_monotoneOn hfin_y
            (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _) hy_le
          rw [stdPart_map_real (germRealOrderRingHom U)] at hst
          have hval_y_eq : stdPart (↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ))
              (fy : Filter.Germ (U : Filter ι) X)) = valSt y :=
            congrArg stdPart (hprod_rep y fy hy_eq)
          rw [← hval_y_eq]
          refine hst.trans ?_
          have hpowK : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
          have hinv : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by rw [one_div, inv_pow]
          change (valSt y₀ + 1) * (1 / 2 : ℝ) ^ K ≤ δ
          rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num) K)]
          have : (valSt y₀ + 1) / δ < (2 : ℝ) ^ K := hK.trans_le hpowK
          rw [div_lt_iff₀ hδ] at this
          linarith
        exact le_antisymm hle_0 h0_le
      · right
        rw [Set.mem_singleton_iff]
        have heq_germs :
            ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y.1 =
            ε * Filter.Germ.map (fun q : X ↦ (q : ℝ)) y₀.1 := by
          rw [← hprod_rep y fy hy_eq, ← hprod_rep y₀ fy₀ hy₀_eq]
          congr 1
          refine Filter.Germ.coe_eq.mpr (heq.mono fun i hpi ↦ ?_)
          change ((fy i : X) : ℝ) = ((fy₀ i : X) : ℝ)
          rw [← hp i, ← hp₀ i, hpi]
        dsimp [valSt]
        rw [heq_germs]
      · exfalso
        obtain ⟨M, hM⟩ := exists_int_gt_of_mk_nonneg (hval_fin y)
        have hy₀_gt : ↑(valSt y₀ / 2) <
            ↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X) := by
          by_contra hnot
          push Not at hnot
          have hfin_lhs : 0 ≤ ArchimedeanClass.mk (↑fe * Filter.Germ.map
              (fun q : X ↦ (q : ℝ)) (fy₀ : Filter.Germ (U : Filter ι) X)) := by
            rw [hprod_rep y₀ fy₀ hy₀_eq]; exact hval_fin y₀
          have hle := stdPart_monotoneOn hfin_lhs
            (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) _) hnot
          rw [stdPart_map_real (germRealOrderRingHom U)] at hle
          have hval_eq : stdPart (↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ))
              (fy₀ : Filter.Germ (U : Filter ι) X)) = valSt y₀ :=
            congrArg stdPart (hprod_rep y₀ fy₀ hy₀_eq)
          linarith
        obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / (valSt y₀ / 2))
        have hp₀_large : ∀ᶠ i in (U : Filter ι), K ≤ p₀ i := by
          have hlt_small : ε < ↑(valSt y₀ / (2 : ℝ) ^ (2 ^ K + 1)) :=
            lt_of_pos_of_archimedean (germRealOrderRingHom U) hε_inf (by positivity)
          rw [← hfe_eq] at hlt_small
          refine ((Filter.Germ.coe_lt.mp hlt_small).and
            ((Filter.Germ.coe_lt.mp hy₀_gt).and hfe_pos)).mono fun i ⟨hs1, hs2, hpos⟩ ↦ ?_
          change valSt y₀ / 2 < fe i * ((fy₀ i : X) : ℝ) at hs2
          rw [← hp₀ i] at hs2
          dsimp only at hs2
          by_contra hnot_k
          push Not at hnot_k
          have hpow_le : (2 : ℝ) ^ (2 ^ p₀ i) ≤ (2 : ℝ) ^ (2 ^ K) :=
            pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : fe i * (2 : ℝ) ^ (2 ^ p₀ i) <
              (valSt y₀ / (2 : ℝ) ^ (2 ^ K + 1)) * (2 : ℝ) ^ (2 ^ K) := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 ^ p₀ i)]
          have h2 : (valSt y₀ / (2 : ℝ) ^ (2 ^ K + 1)) * (2 : ℝ) ^ (2 ^ K) = valSt y₀ / 2 := by
            rw [pow_succ]; field_simp
          linarith
        have hM_ev : ∀ᶠ i in (U : Filter ι), fe i * ((fy i : X) : ℝ) ≤ (M : ℝ) := by
          have hM' : ↑fe * Filter.Germ.map (fun q : X ↦ (q : ℝ))
              (fy : Filter.Germ (U : Filter ι) X) < (germRealOrderRingHom U) M := by
            rw [hprod_rep y fy hy_eq]; exact hM
          refine (Filter.Germ.coe_lt.mp hM').mono fun i hm ↦ ?_
          change fe i * ((fy i : X) : ℝ) < (M : ℝ) at hm
          exact hm.le
        have hcontra :=
          ((hgt.and hp₀_large).and ((Filter.Germ.coe_lt.mp hy₀_gt).and (hM_ev.and hfe_pos))).exists
        obtain ⟨i, ⟨hpi, hpK⟩, hy0i, hmi, hpos⟩ := hcontra
        change valSt y₀ / 2 < fe i * ((fy₀ i : X) : ℝ) at hy0i
        rw [← hp₀ i] at hy0i
        rw [← hp i] at hmi
        dsimp only at hy0i hmi
        have h2p : 2 ^ p₀ i + K ≤ 2 ^ p i := by
          have h1 : 2 ^ p₀ i + 2 ^ p₀ i ≤ 2 ^ (p₀ i + 1) := by rw [pow_succ]; omega
          have h2 : 2 ^ (p₀ i + 1) ≤ 2 ^ p i := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3 : K ≤ 2 ^ p₀ i :=
            (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) hpK)
          omega
        have hpow_mul : (2 : ℝ) ^ (2 ^ p₀ i) * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 ^ p i) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) h2p
        have hpowK : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
        have hM_lt : (M : ℝ) < (valSt y₀ / 2) * (2 : ℝ) ^ K := by
          have := (div_lt_iff₀ (half_pos hy₀)).mp hK
          nlinarith
        nlinarith
    let toPair : FiniteGalaxy U O ε → ({0, valSt y₀} : Set ℝ) := fun y ↦ ⟨valSt y, hmem_pair y⟩
    have hdist_toPair (x y : FiniteGalaxy U O ε) :
        dist (toPair x) (toPair y) = stdPart (rescaledStarDist U ε x.1 y.1) := by
      rw [Subtype.dist_eq, Real.dist_eq, ← stdPart_sub (hval_fin x) (hval_fin y)]
      have habs :
          |ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) x.1 -
            ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| =
          rescaledStarDist U ε x.1 y.1 := by
        rw [← mul_sub, abs_mul, abs_of_pos hε, rescaledStarDist_def, starDist_def]
        congr 1
        refine Filter.Germ.inductionOn₂ x.1 y.1 fun fx fy ↦
          Filter.Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
        change |((fx i : X) : ℝ) - ((fy i : X) : ℝ)| = dist (fx i) (fy i)
        rw [Subtype.dist_eq, Real.dist_eq]
      rw [← stdPart_abs_of_fin, habs]
    let fwd : AsymptoticSpace U O hε.le → ({0, valSt y₀} : Set ℝ) :=
      AsymptoticSpace.lift U hε.le toPair fun x y hxy ↦ by
        rw [← dist_eq_zero, hdist_toPair, hxy]
    have hfwd_isom : Isometry fwd := by
      refine Isometry.of_dist_eq fun a b ↦ ?_
      induction a using AsymptoticSpace.ind U hε.le with | mk x =>
      induction b using AsymptoticSpace.ind U hε.le with | mk y =>
      dsimp [fwd]
      rw [AsymptoticSpace.lift_mk, AsymptoticSpace.lift_mk, AsymptoticSpace.dist_mk]
      exact hdist_toPair x y
    have hsurj : Function.Surjective fwd := by
      rintro ⟨s, hs⟩
      rcases hs with rfl | rfl
      · refine ⟨AsymptoticSpace.mk U hε.le
            ⟨↑O, by rw [rescaledStarDist_def, starDist_self, mul_zero, mk_zero]; exact le_top⟩, ?_⟩
        dsimp [fwd]
        rw [AsymptoticSpace.lift_mk]
        apply Subtype.ext
        change stdPart (ε * ↑(2 : ℝ)) = 0
        rw [stdPart_eq_zero]
        have h2_mk : ArchimedeanClass.mk (↑(2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) = 0 :=
          mk_map_of_archimedean' (germRealOrderRingHom U) (by norm_num)
        rw [mk_mul, h2_mk, add_zero]
        exact hε_inf.ne'
      · exact ⟨AsymptoticSpace.mk U hε.le y₀, rfl⟩
    let e := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hsurj⟩
    exact ⟨IsometryEquiv.mk e hfwd_isom⟩
  · right
    push Not at hall0
    have hval0 (y : FiniteGalaxy U O ε) : valSt y = 0 :=
      le_antisymm (hall0 y) (hvalSt_nonneg y)
    let toZero : FiniteGalaxy U O ε → ({0} : Set ℝ) := fun y ↦ ⟨valSt y, hval0 y⟩
    have hdist_toZero (x y : FiniteGalaxy U O ε) :
        dist (toZero x) (toZero y) = stdPart (rescaledStarDist U ε x.1 y.1) := by
      rw [Subtype.dist_eq, Real.dist_eq, ← stdPart_sub (hval_fin x) (hval_fin y)]
      have habs :
          |ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) x.1 -
            ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) y.1| =
          rescaledStarDist U ε x.1 y.1 := by
        rw [← mul_sub, abs_mul, abs_of_pos hε, rescaledStarDist_def, starDist_def]
        congr 1
        refine Filter.Germ.inductionOn₂ x.1 y.1 fun fx fy ↦
          Filter.Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
        change |((fx i : X) : ℝ) - ((fy i : X) : ℝ)| = dist (fx i) (fy i)
        rw [Subtype.dist_eq, Real.dist_eq]
      rw [← stdPart_abs_of_fin, habs]
    let fwd : AsymptoticSpace U O hε.le → ({0} : Set ℝ) :=
      AsymptoticSpace.lift U hε.le toZero fun x y hxy ↦ by
        rw [← dist_eq_zero, hdist_toZero, hxy]
    have hfwd_isom : Isometry fwd := by
      refine Isometry.of_dist_eq fun a b ↦ ?_
      induction a using AsymptoticSpace.ind U hε.le with | mk x =>
      induction b using AsymptoticSpace.ind U hε.le with | mk y =>
      dsimp [fwd]
      rw [AsymptoticSpace.lift_mk, AsymptoticSpace.lift_mk, AsymptoticSpace.dist_mk]
      exact hdist_toZero x y
    have hsurj : Function.Surjective fwd := by
      rintro ⟨s, hs⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨AsymptoticSpace.mk U hε.le
          ⟨↑O, by rw [rescaledStarDist_def, starDist_self, mul_zero, mk_zero]; exact le_top⟩, ?_⟩
      dsimp [fwd]
      rw [AsymptoticSpace.lift_mk]
      apply Subtype.ext
      exact hval0 _
    let e := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hsurj⟩
    exact ⟨IsometryEquiv.mk e hfwd_isom⟩

/-- Non-singleton branch witness for Example 4 (`main.tex:220–225`): on
$U = \mathrm{hyperfilter}(\mathbb{N})$ with $\varepsilon_n = 2^{-2^n}$, we have
$\varepsilon \cdot 2^{2^n} = 1$, realizing the two-point branch $\{0, 1\}$. -/
theorem example4_twoPowTwoPow_nonempty_pair_witness :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let ε : Filter.Germ (U : Filter ℕ) ℝ :=
      ((fun n : ℕ ↦ ((2 : ℝ) ^ (2 ^ n))⁻¹ : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
    let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n))
    let O : X := ⟨2, 0, by norm_num⟩
    ∃ (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε),
      Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0, (1 : ℝ)} : Set ℝ)) := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let ε : Filter.Germ (U : Filter ℕ) ℝ :=
    ((fun n : ℕ ↦ ((2 : ℝ) ^ (2 ^ n))⁻¹ : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
  let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n))
  let O : X := ⟨2, 0, by norm_num⟩
  have hε_pos : 0 < ε := Filter.Germ.coe_lt.mpr (Eventually.of_forall fun _ ↦ by positivity)
  have hε_inf : 0 < ArchimedeanClass.mk ε := by
    rw [← ArchimedeanClass.mk_one, lt_iff_not_ge, ArchimedeanClass.mk_le_mk]
    rintro ⟨m, hm⟩
    rw [abs_of_nonneg (zero_le_one : (0 : Filter.Germ (U : Filter ℕ) ℝ) ≤ 1),
      _root_.nsmul_eq_mul, abs_of_nonneg hε_pos.le] at hm
    have hm_ev := Filter.Germ.coe_le.mp hm
    have hge_ev : ∀ᶠ k : ℕ in (U : Filter ℕ), m + 1 ≤ k :=
      Filter.Eventually.mono
        (Filter.hyperfilter_le_cofinite (Set.finite_lt_nat (m + 1)).compl_mem_cofinite)
        fun k (hk : ¬ k < m + 1) ↦ not_lt.mp hk
    obtain ⟨k, hm1, hk⟩ := (hm_ev.and hge_ev).exists
    change (1 : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ (2 ^ k))⁻¹ at hm1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
    have hk_lt : (m : ℝ) < (2 : ℝ) ^ (2 ^ k) := by
      have hm_lt_k : m < k := by omega
      have hnat : m < 2 ^ (2 ^ k) :=
        hm_lt_k.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have hlt1 : (m : ℝ) * ((2 : ℝ) ^ (2 ^ k))⁻¹ < 1 :=
      (mul_inv_lt_iff₀ h2pos).mpr (by simpa using hk_lt)
    linarith
  refine ⟨hε_pos, hε_inf, ?_⟩
  let y₀_germ : Filter.Germ (U : Filter ℕ) X :=
    ((fun n : ℕ ↦ (⟨(2 : ℝ) ^ (2 ^ n), n, rfl⟩ : X)) : Filter.Germ (U : Filter ℕ) X)
  have hy₀_gal : 0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε (↑O) y₀_germ) := by
    have hle1 : rescaledStarDist U ε (↑O) y₀_germ ≤ (1 : Filter.Germ (U : Filter ℕ) ℝ) := by
      rw [rescaledStarDist_def, starDist_def]
      refine Filter.Germ.coe_le.mpr (Eventually.of_forall fun n ↦ ?_)
      change ((2 : ℝ) ^ (2 ^ n))⁻¹ * dist O ⟨(2 : ℝ) ^ (2 ^ n), n, rfl⟩ ≤ 1
      rw [Subtype.dist_eq, Real.dist_eq]
      have hO : (O : ℝ) = 2 := rfl
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ≤ 2 ^ (2 ^ n) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
        exact_mod_cast h2
      rw [hO, abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr h2ge)]
      have hpos : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
      have hinv : ((2 : ℝ) ^ (2 ^ n))⁻¹ * ((2 : ℝ) ^ (2 ^ n) - 2) =
          1 - 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
        rw [mul_sub, inv_mul_cancel₀ hpos]; ring
      rw [hinv]
      have : 0 ≤ 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by positivity
      linarith
    exact (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1).trans
      (mk_antitoneOn (mul_nonneg hε_pos.le (starDist_nonneg U (↑O) y₀_germ))
        (zero_le_one : (0 : Filter.Germ (U : Filter ℕ) ℝ) ≤ 1) hle1)
  let y₀ : FiniteGalaxy U O ε := ⟨y₀_germ, hy₀_gal⟩
  let yO : FiniteGalaxy U O ε :=
    ⟨↑O, by rw [rescaledStarDist_def, starDist_self, mul_zero, mk_zero]; exact le_top⟩
  have hdist_O_y₀ : dist (AsymptoticSpace.mk U hε_pos.le yO)
      (AsymptoticSpace.mk U hε_pos.le y₀) = 1 := by
    rw [AsymptoticSpace.dist_mk]
    have hdiff : rescaledStarDist U ε yO.1 y₀.1 = 1 - (2 : Filter.Germ (U : Filter ℕ) ℝ) * ε := by
      rw [rescaledStarDist_def, starDist_def]
      refine Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
      change ((2 : ℝ) ^ (2 ^ n))⁻¹ * dist O ⟨(2 : ℝ) ^ (2 ^ n), n, rfl⟩ =
        1 - 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹
      rw [Subtype.dist_eq, Real.dist_eq]
      have hO : (O : ℝ) = 2 := rfl
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ≤ 2 ^ (2 ^ n) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
        exact_mod_cast h2
      rw [hO, abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr h2ge)]
      have hpos : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
      rw [mul_sub, inv_mul_cancel₀ hpos]; ring
    rw [hdiff]
    have h2ε_inf : 0 < ArchimedeanClass.mk ((2 : Filter.Germ (U : Filter ℕ) ℝ) * ε) := by
      rw [mk_mul]
      have h2mk : ArchimedeanClass.mk ((2 : Filter.Germ (U : Filter ℕ) ℝ)) = 0 :=
        mk_map_of_archimedean' (germRealOrderRingHom U) (by norm_num : (2 : ℝ) ≠ 0)
      rwa [h2mk, zero_add]
    rw [← map_one (germRealOrderRingHom U),
      stdPart_sub (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1) h2ε_inf.le,
      stdPart_map_real, stdPart_eq_zero.mpr h2ε_inf.ne', sub_zero]
  rcases example4_twoPowTwoPow_dichotomy U hε_pos hε_inf with ⟨c, hc, ⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have hc_eq : c = 1 := by
      have he_dist := e.dist_eq (AsymptoticSpace.mk U hε_pos.le yO)
        (AsymptoticSpace.mk U hε_pos.le y₀)
      rw [hdist_O_y₀] at he_dist
      rcases (e (AsymptoticSpace.mk U hε_pos.le yO)).2 with ha | ha <;>
        rcases (e (AsymptoticSpace.mk U hε_pos.le y₀)).2 with hb | hb
      · exfalso
        have h0 : dist (e (AsymptoticSpace.mk U hε_pos.le yO))
            (e (AsymptoticSpace.mk U hε_pos.le y₀)) = 0 := by
          rw [Subtype.dist_eq, ha, hb, dist_self]
        linarith
      · rw [Subtype.dist_eq, ha, hb, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hc] at he_dist
        exact he_dist
      · rw [Subtype.dist_eq, ha, hb, Real.dist_eq, sub_zero, abs_of_pos hc] at he_dist
        exact he_dist
      · exfalso
        have h0 : dist (e (AsymptoticSpace.mk U hε_pos.le yO))
            (e (AsymptoticSpace.mk U hε_pos.le y₀)) = 0 := by
          rw [Subtype.dist_eq, ha, hb, dist_self]
        linarith
    subst hc_eq
    exact ⟨e⟩
  · exfalso
    have h0 : dist (e (AsymptoticSpace.mk U hε_pos.le yO))
        (e (AsymptoticSpace.mk U hε_pos.le y₀)) = 0 := by
      rcases (e (AsymptoticSpace.mk U hε_pos.le yO)).2 with ha
      rcases (e (AsymptoticSpace.mk U hε_pos.le y₀)).2 with hb
      rw [Subtype.dist_eq, ha, hb, dist_self]
    rw [e.dist_eq, hdist_O_y₀] at h0
    norm_num at h0

/-- Singleton branch witness for Example 4 (`main.tex:220–225`): on
$U = \mathrm{hyperfilter}(\mathbb{N})$ with $\varepsilon_n = 2^{-(2^n + n)}$, every product
$\varepsilon_n \cdot 2^{2^k}$ is either infinitesimal or infinite, realizing the singleton branch
$\{0\}$. -/
theorem example4_twoPowTwoPow_singleton_witness :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let ε : Filter.Germ (U : Filter ℕ) ℝ :=
      ((fun n : ℕ ↦ ((2 : ℝ) ^ (2 ^ n + n))⁻¹ : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
    let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n))
    let O : X := ⟨2, 0, by norm_num⟩
    ∃ (hε : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε),
      Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0} : Set ℝ)) := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let ε : Filter.Germ (U : Filter ℕ) ℝ :=
    ((fun n : ℕ ↦ ((2 : ℝ) ^ (2 ^ n + n))⁻¹ : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
  let X := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n))
  let O : X := ⟨2, 0, by norm_num⟩
  have hε_pos : 0 < ε := Filter.Germ.coe_lt.mpr (Eventually.of_forall fun _ ↦ by positivity)
  have hε_inf : 0 < ArchimedeanClass.mk ε := by
    rw [← ArchimedeanClass.mk_one, lt_iff_not_ge, ArchimedeanClass.mk_le_mk]
    rintro ⟨m, hm⟩
    rw [abs_of_nonneg (zero_le_one : (0 : Filter.Germ (U : Filter ℕ) ℝ) ≤ 1),
      _root_.nsmul_eq_mul, abs_of_nonneg hε_pos.le] at hm
    have hm_ev := Filter.Germ.coe_le.mp hm
    have hge_ev : ∀ᶠ k : ℕ in (U : Filter ℕ), m + 1 ≤ k :=
      Filter.Eventually.mono
        (Filter.hyperfilter_le_cofinite (Set.finite_lt_nat (m + 1)).compl_mem_cofinite)
        fun k (hk : ¬ k < m + 1) ↦ not_lt.mp hk
    obtain ⟨k, hm1, hk⟩ := (hm_ev.and hge_ev).exists
    change (1 : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ (2 ^ k + k))⁻¹ at hm1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k + k) := by positivity
    have hk_lt : (m : ℝ) < (2 : ℝ) ^ (2 ^ k + k) := by
      have hm_lt_k : m < k := by omega
      have hnat : m < 2 ^ (2 ^ k + k) :=
        hm_lt_k.trans (Nat.lt_two_pow_self.trans
          (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))))
      exact_mod_cast hnat
    have hnot : (m : ℝ) * ((2 : ℝ) ^ (2 ^ k + k))⁻¹ < 1 :=
      (mul_inv_lt_iff₀ h2pos).mpr (by simpa using hk_lt)
    linarith
  refine ⟨hε_pos, hε_inf, ?_⟩
  rcases example4_twoPowTwoPow_dichotomy U hε_pos hε_inf with ⟨c, hc, ⟨e⟩⟩ | he
  · exfalso
    let x := e.symm ⟨0, Set.mem_insert 0 _⟩
    let y := e.symm ⟨c, Set.mem_insert_of_mem 0 rfl⟩
    have hdist_pos : 0 < dist x y := by
      have h := e.dist_eq x y
      simp only [x, y, IsometryEquiv.apply_symm_apply, Subtype.dist_eq, Real.dist_eq, zero_sub,
        abs_neg, abs_of_pos hc] at h
      linarith
    have hst_zero : ∀ z : FiniteGalaxy U O ε,
        stdPart (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) z.1) = 0 := by
      intro z
      obtain ⟨fz, hfz⟩ := Quot.exists_rep z.1
      have hfz' : (fz : Filter.Germ (U : Filter ℕ) X) = z.1 := hfz
      choose p hp using fun n ↦ (fz n).2
      obtain ⟨M, hM⟩ := exists_int_gt_of_mk_nonneg z.2
      have hM_ev : ∀ᶠ n : ℕ in (U : Filter ℕ),
          ((2 : ℝ) ^ (2 ^ n + n))⁻¹ * dist O (fz n) < (M : ℝ) := by
        have hM' : rescaledStarDist U ε (↑O) (fz : Filter.Germ (U : Filter ℕ) X) <
            (germRealOrderRingHom U) M := by
          rw [hfz']; exact hM
        rw [rescaledStarDist_def, starDist_def] at hM'
        exact Filter.Germ.coe_lt.mp hM'
      have htrich : (∀ᶠ n in (U : Filter ℕ), p n ≤ n) ∨
          (∀ᶠ n in (U : Filter ℕ), n < p n) :=
        Ultrafilter.eventually_or.mp (Eventually.of_forall fun n ↦ le_or_gt (p n) n)
      rcases htrich with hle | hgt
      · have hinf : 0 < ArchimedeanClass.mk (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ))
            (fz : Filter.Germ (U : Filter ℕ) X)) := by
          rw [← ArchimedeanClass.mk_one, lt_iff_not_ge, ArchimedeanClass.mk_le_mk]
          rintro ⟨m, hm⟩
          rw [abs_of_nonneg (zero_le_one : (0 : Filter.Germ (U : Filter ℕ) ℝ) ≤ 1),
            _root_.nsmul_eq_mul, abs_mul, abs_of_pos hε_pos] at hm
          have hge_ev : ∀ᶠ k : ℕ in (U : Filter ℕ), m + 1 ≤ k :=
            Filter.Eventually.mono
              (Filter.hyperfilter_le_cofinite (Set.finite_lt_nat (m + 1)).compl_mem_cofinite)
              fun k (hk : ¬ k < m + 1) ↦ not_lt.mp hk
          obtain ⟨k, hm1, hk_le, hk_big⟩ := ((Filter.Germ.coe_le.mp hm).and (hle.and hge_ev)).exists
          change (1 : ℝ) ≤ (m : ℝ) * (((2 : ℝ) ^ (2 ^ k + k))⁻¹ * |(fz k : ℝ)|) at hm1
          rw [← hp k, abs_of_nonneg (by positivity)] at hm1
          have hpow1 : (2 : ℝ) ^ (2 ^ p k) ≤ (2 : ℝ) ^ (2 ^ k) :=
            pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk_le)
          have hadd : (2 : ℝ) ^ (2 ^ k + k) = (2 : ℝ) ^ (2 ^ k) * (2 : ℝ) ^ k := pow_add 2 _ _
          have hinv_le : ((2 : ℝ) ^ (2 ^ k + k))⁻¹ * (2 : ℝ) ^ (2 ^ p k) ≤ ((2 : ℝ) ^ k)⁻¹ := by
            rw [hadd, mul_inv, mul_comm ((2 : ℝ) ^ (2 ^ k))⁻¹ _]
            calc ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (2 ^ k))⁻¹ * (2 : ℝ) ^ (2 ^ p k)
                ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (2 ^ k))⁻¹ * (2 : ℝ) ^ (2 ^ k) := by
                  gcongr
              _ = ((2 : ℝ) ^ k)⁻¹ := by
                  rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hm_lt_2k : (m : ℝ) < (2 : ℝ) ^ k := by
            have : m < 2 ^ k := (by omega : m < k).trans Nat.lt_two_pow_self
            exact_mod_cast this
          have hm_le_inv : (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ < 1 :=
            (mul_inv_lt_iff₀ h2k_pos).mpr (by simpa using hm_lt_2k)
          have h1 : (1 : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
            hm1.trans (mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg m))
          linarith
        rw [← hfz']
        exact stdPart_eq_zero.mpr hinf.ne'
      · exfalso
        have hm_pos : (0 : ℝ) ≤ max (M : ℝ) 0 := le_max_right _ _
        obtain ⟨N, hN⟩ := exists_nat_gt (max (M : ℝ) 0 + 2)
        have hge_ev : ∀ᶠ k : ℕ in (U : Filter ℕ), N + 3 ≤ k :=
          Filter.Eventually.mono
            (Filter.hyperfilter_le_cofinite (Set.finite_lt_nat (N + 3)).compl_mem_cofinite)
            fun k (hk : ¬ k < N + 3) ↦ not_lt.mp hk
        obtain ⟨k, hMk, hpk, hkN⟩ := (hM_ev.and (hgt.and hge_ev)).exists
        rw [Subtype.dist_eq, Real.dist_eq, ← hp k] at hMk
        have hO_eq : (O : ℝ) = 2 := rfl
        rw [hO_eq] at hMk
        have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ p k) := by
          have : 1 ≤ 2 ^ p k := Nat.one_le_two_pow
          exact_mod_cast (by calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (2 ^ p k) := Nat.pow_le_pow_right (by norm_num) this)
        rw [abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr h2ge)] at hMk
        have hpk_ge : 2 * 2 ^ k ≤ 2 ^ p k := by
          have h1 : k + 1 ≤ p k := hpk
          have h2 : 2 ^ (k + 1) ≤ 2 ^ p k := Nat.pow_le_pow_right (by norm_num) h1
          rwa [pow_succ'] at h2
        have htwo_mul : ∀ m ≥ 2, 2 * m ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => decide
          | succ m hm ih => rw [pow_succ']; omega
        have hk_le_2k : k + N ≤ 2 ^ k := by
          have := htwo_mul k (by omega)
          omega
        have hexp_le : (2 ^ k + k) + N ≤ 2 ^ p k := by omega
        have hpow_mul : (2 : ℝ) ^ (2 ^ k + k) * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 ^ p k) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) hexp_le
        have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k + k) := by positivity
        have hlow : (2 : ℝ) ^ N ≤ ((2 : ℝ) ^ (2 ^ k + k))⁻¹ * (2 : ℝ) ^ (2 ^ p k) := by
          rw [inv_mul_eq_div, le_div_iff₀ hpos_pow]
          simpa [mul_comm] using hpow_mul
        have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
        have hupper : ((2 : ℝ) ^ (2 ^ k + k))⁻¹ * (2 : ℝ) ^ (2 ^ p k) -
            ((2 : ℝ) ^ (2 ^ k + k))⁻¹ * 2 < (M : ℝ) := by
          simpa [mul_sub] using hMk
        have htwo_le : ((2 : ℝ) ^ (2 ^ k + k))⁻¹ * 2 ≤ 2 := by
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k + k) := one_le_pow₀ (by norm_num)
          have hinv1 : ((2 : ℝ) ^ (2 ^ k + k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
          nlinarith
        linarith [le_max_left (M : ℝ) 0]
    have hdist0 : dist x y = 0 := by
      induction x using AsymptoticSpace.ind U hε_pos.le with | mk fx =>
      induction y using AsymptoticSpace.ind U hε_pos.le with | mk fy =>
      rw [AsymptoticSpace.dist_mk]
      have hle_sum : rescaledStarDist U ε fx.1 fy.1 ≤
          ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fx.1 +
          ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fy.1 := by
        rw [rescaledStarDist_def, starDist_def]
        refine Filter.Germ.inductionOn₂ fx.1 fy.1 fun gx gy ↦ Filter.Germ.coe_le.mpr ?_
        have hfe_pos : ∀ᶠ i in (U : Filter ℕ), 0 < ((2 : ℝ) ^ (2 ^ i + i))⁻¹ :=
          Eventually.of_forall fun _ ↦ by positivity
        refine hfe_pos.mono fun i hpos ↦ ?_
        change ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * dist (gx i) (gy i) ≤
          ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gx i : ℝ) + ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gy i : ℝ)
        rw [Subtype.dist_eq, Real.dist_eq]
        obtain ⟨k1, hk1⟩ := (gx i).2
        obtain ⟨k2, hk2⟩ := (gy i).2
        have hx_nn : 0 ≤ ((gx i : X) : ℝ) := by rw [← hk1]; positivity
        have hy_nn : 0 ≤ ((gy i : X) : ℝ) := by rw [← hk2]; positivity
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rcases le_total ((gx i : X) : ℝ) ((gy i : X) : ℝ) with hxy | hxy
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      have hfin_x : 0 ≤ ArchimedeanClass.mk (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fx.1) := by
        have hle : ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fx.1 ≤
            rescaledStarDist U ε (↑O) fx.1 + ↑(2 : ℝ) := by
          rw [rescaledStarDist_def, starDist_def]
          refine Filter.Germ.inductionOn fx.1 fun gx ↦
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun i ↦ ?_)
          change ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gx i : ℝ) ≤
            ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * dist O (gx i) + 2
          rw [Subtype.dist_eq, Real.dist_eq]
          have hO_eq : (O : ℝ) = 2 := rfl
          rw [hO_eq]
          have h2_le1 : ((2 : ℝ) ^ (2 ^ i + i))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hpos : 0 < ((2 : ℝ) ^ (2 ^ i + i))⁻¹ := by positivity
          rcases le_total 2 ((gx i : X) : ℝ) with hge | hlt
          · rw [abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr hge)]; nlinarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hlt)]; nlinarith
        have hnn : 0 ≤ ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fx.1 := by
          refine Filter.Germ.inductionOn fx.1 fun gx ↦
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun i ↦ ?_)
          change 0 ≤ ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gx i : ℝ)
          obtain ⟨k, hk⟩ := (gx i).2
          rw [← hk]; positivity
        have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑O) fx.1 + ↑(2 : ℝ) :=
          add_nonneg (mul_nonneg hε_pos.le (starDist_nonneg U (↑O) fx.1))
            (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by norm_num))
        have hfin_rhs : 0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε (↑O) fx.1 + ↑(2 : ℝ)) :=
          le_trans (le_min fx.2 (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 2))
            (min_le_mk_add _ _)
        exact hfin_rhs.trans (mk_antitoneOn hnn hrhs_nn hle)
      have hfin_y : 0 ≤ ArchimedeanClass.mk (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fy.1) := by
        have hle : ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fy.1 ≤
            rescaledStarDist U ε (↑O) fy.1 + ↑(2 : ℝ) := by
          rw [rescaledStarDist_def, starDist_def]
          refine Filter.Germ.inductionOn fy.1 fun gy ↦
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun i ↦ ?_)
          change ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gy i : ℝ) ≤
            ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * dist O (gy i) + 2
          rw [Subtype.dist_eq, Real.dist_eq]
          have hO_eq : (O : ℝ) = 2 := rfl
          rw [hO_eq]
          have h2_le1 : ((2 : ℝ) ^ (2 ^ i + i))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hpos : 0 < ((2 : ℝ) ^ (2 ^ i + i))⁻¹ := by positivity
          rcases le_total 2 ((gy i : X) : ℝ) with hge | hlt
          · rw [abs_sub_comm 2 _, abs_of_nonneg (sub_nonneg.mpr hge)]; nlinarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hlt)]; nlinarith
        have hnn : 0 ≤ ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fy.1 := by
          refine Filter.Germ.inductionOn fy.1 fun gy ↦
            Filter.Germ.coe_le.mpr (Eventually.of_forall fun i ↦ ?_)
          change 0 ≤ ((2 : ℝ) ^ (2 ^ i + i))⁻¹ * (gy i : ℝ)
          obtain ⟨k, hk⟩ := (gy i).2
          rw [← hk]; positivity
        have hrhs_nn : 0 ≤ rescaledStarDist U ε (↑O) fy.1 + ↑(2 : ℝ) :=
          add_nonneg (mul_nonneg hε_pos.le (starDist_nonneg U (↑O) fy.1))
            (Filter.Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by norm_num))
        have hfin_rhs : 0 ≤ ArchimedeanClass.mk (rescaledStarDist U ε (↑O) fy.1 + ↑(2 : ℝ)) :=
          le_trans (le_min fy.2 (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 2))
            (min_le_mk_add _ _)
        exact hfin_rhs.trans (mk_antitoneOn hnn hrhs_nn hle)
      have hfin_sum : 0 ≤ ArchimedeanClass.mk
          (ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fx.1 +
          ε * Filter.Germ.map (fun p : X ↦ (p : ℝ)) fy.1) :=
        le_trans (le_min hfin_x hfin_y) (min_le_mk_add _ _)
      have hle_st := stdPart_monotoneOn
        (finite_rescaledStarDist_of_mem_galaxy U hε_pos.le fx fy) hfin_sum hle_sum
      rw [stdPart_add hfin_x hfin_y, hst_zero fx, hst_zero fy, add_zero] at hle_st
      exact le_antisymm hle_st
        (stdPart_nonneg (mul_nonneg hε_pos.le (starDist_nonneg U fx.1 fy.1)))
    linarith
  · exact he

/-- Counterexample showing that in Example 3 (`main.tex:218`), choosing $n \in {}^*\mathbf{Z}_+$
with $1/2 \le \varepsilon \cdot 2^n < 1$ can yield standard part $c = \mathrm{st}(\varepsilon \cdot
2^n) = 1$ (e.g. for $\varepsilon = \frac{1}{2}(1 - \eta)$ with $0 < \eta$ infinitesimal and
$n = 1$), so the normalization parameter $c$ ranges over $[1/2, 1]$ before shifting $n$. -/
theorem example3_stdPart_one_counterexample {ι : Type*} (U : Ultrafilter ι)
    {η : Filter.Germ (U : Filter ι) ℝ}
    (hη_pos : 0 < η) (hη_inf : 0 < ArchimedeanClass.mk η) :
    let ε := ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) * (1 - η)
    ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) ≤ ε * (2 : Filter.Germ (U : Filter ι) ℝ) ∧
      ε * (2 : Filter.Germ (U : Filter ι) ℝ) < 1 ∧
      stdPart (ε * (2 : Filter.Germ (U : Filter ι) ℝ)) = 1 := by
  have hη_lt_half : η < ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) :=
    lt_of_pos_of_archimedean (germRealOrderRingHom U) hη_inf (by norm_num)
  have hprod : (((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) * (1 - η)) *
      (2 : Filter.Germ (U : Filter ι) ℝ) = 1 - η := by
    have h2 : (((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) *
        (2 : Filter.Germ (U : Filter ι) ℝ)) = 1 :=
      Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by norm_num)
    calc
      (((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) * (1 - η)) *
          (2 : Filter.Germ (U : Filter ι) ℝ) =
          (((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) *
            (2 : Filter.Germ (U : Filter ι) ℝ)) * (1 - η) := by ring
      _ = 1 - η := by rw [h2, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod]
    have h1 : ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) +
        ((1 / 2 : ℝ) : Filter.Germ (U : Filter ι) ℝ) = 1 :=
      Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by norm_num)
    linarith
  · rw [hprod]
    linarith
  · rw [hprod, ← map_one (germRealOrderRingHom U),
      stdPart_sub (mk_map_nonneg_of_archimedean (germRealOrderRingHom U) 1) hη_inf.le,
      stdPart_map_real (germRealOrderRingHom U), stdPart_eq_zero.mpr hη_inf.ne', sub_zero]

end Papers.arxiv_2604_13089
