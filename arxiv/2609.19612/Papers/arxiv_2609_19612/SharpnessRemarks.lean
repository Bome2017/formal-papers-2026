module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.MeetContinuous
public import PaperLib.Topology.Order.LowerScottSpectrum
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2609_19612.CofinalChains

/-!
# Remarks on the Proof Hypotheses and Sharpness Counterexamples

This module formalizes Section 6 of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), establishing
the three sharpness counterexamples illustrating the roles of meet-continuity, countability, and
strictly smaller endpoints in punctured intervals:

1. **Failure of meet-continuity (`Order.FiniteOrUniv ℕ`)**: in the countable complete lattice
   $\mathrm{Fin}(\mathbb{N}) \cup \{\mathbb{N}\}$, the ascending sequence of finite even sets has
   supremum $\mathbb{N}$, whereas meeting with $\{1\}$ gives $\emptyset$ at every stage.
2. **Failure of coordinate isolation without countability (`Set ℕ`)**: in the uncountable powerset
   lattice $\mathcal{P}(\mathbb{N})$ with $p_n = \{0, \ldots, n - 1\}$ and $S$ the set of all
   infinite subsets of $\mathbb{N}$, no $t \in S$ is isolated by any finite meet coordinate, even
   though $\Sigma\mathcal{P}(\mathbb{N})$ is sober.
3. **Necessity of $t < \bigvee J$ in punctured intervals (`(ω + 1) × (ω + 1)`)**: in the countable
   meet-continuous complete lattice $(\omega + 1)^2$ with $J = \mathbb{N}^2$ and
   $r = \bigvee J = (\omega, \omega)$, $(\omega, m) \notin J$ shares the $m$-th meet coordinate
   with $r$, no punctured interval $[s, r)$ with $s \in J$ is contained in $J$, whereas
   $s_0 = (0, 0)$ and $t_0 = (\omega, 0) < r$ yield a directed punctured interval
   $[s_0, t_0) = \{(n, 0) : n \in \mathbb{N}\} \subseteq J$ with $\bigvee [s_0, t_0) = t_0 < r$.

## Main declarations

- `Papers.arxiv_2609_19612.finNatWithTop_evenSeq`,
  `Papers.arxiv_2609_19612.finNatWithTop_evenSeq_strictMono`,
  `Papers.arxiv_2609_19612.finNatWithTop_iSup_evenSeq`,
  `Papers.arxiv_2609_19612.finNatWithTop_singleton_one_inf_evenSeq_ne`: failure of coordinate
  recovery (`eq:recover`) in $\mathrm{Fin}(\mathbb{N}) \cup \{\mathbb{N}\}$
  (`Order.FiniteOrUniv ℕ`).
- `Papers.arxiv_2609_19612.powersetNat_no_meet_coordinate_isolation`,
  `Papers.arxiv_2609_19612.quasiSober_withScott_set_nat`: failure of `lem:isolation` in
  $\mathcal{P}(\mathbb{N})$ together with Scott sobriety of $\mathcal{P}(\mathbb{N})$.
- `Papers.arxiv_2609_19612.OmegaPlusOneSq`,
  `Papers.arxiv_2609_19612.omegaPlusOneSq_finiteIdeal`,
  `Papers.arxiv_2609_19612.omegaPlusOneSq_puncture_sharpness`: $(\omega + 1)^2$
  counterexample showing why `lem:puncture` must allow $t < \bigvee J$.

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - Section 6, paragraph 1 (lines 379--384): `finNatWithTop_evenSeq`,
    `finNatWithTop_evenSeq_strictMono`, `finNatWithTop_iSup_evenSeq`,
    `finNatWithTop_singleton_one_inf_evenSeq_ne`
  - Section 6, paragraph 2 (lines 385--386): `powersetNat_no_meet_coordinate_isolation`,
    `quasiSober_withScott_set_nat`
  - Section 6, paragraph 3 (lines 387--396): `OmegaPlusOneSq`, `omegaPlusOneSq_finiteIdeal`,
    `omegaPlusOneSq_puncture_sharpness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order TopologicalSpace Topology

/-! ### 1. Non-Meet-Continuous Complete Lattice `Fin(ℕ) ∪ {ℕ}` -/

/-- The ascending sequence of finite sets of even numbers $p_n = \{2k : 0 \le k \le n\}$ in
`Order.FiniteOrUniv ℕ` ($\mathrm{Fin}(\mathbb{N}) \cup \{\mathbb{N}\}$). -/
noncomputable def finNatWithTop_evenSeq (n : ℕ) : FiniteOrUniv ℕ :=
  ⟨((Finset.range (n + 1)).image (fun k ↦ 2 * k) : Set ℕ), Or.inl (Finset.finite_toSet _)⟩

/-- `finNatWithTop_evenSeq` is strictly ascending. -/
theorem finNatWithTop_evenSeq_strictMono : StrictMono finNatWithTop_evenSeq := by
  intro m n hmn
  refine lt_of_le_of_ne ?_ ?_
  · rw [← FiniteOrUniv.coe_le_coe]
    intro x hx
    simp only [finNatWithTop_evenSeq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.succ_le_succ hmn.le), rfl⟩
  · intro heq
    have hmem : 2 * n ∈ (finNatWithTop_evenSeq m : Set ℕ) := by
      rw [heq]
      simp only [finNatWithTop_evenSeq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio]
      exact ⟨n, Nat.lt_succ_self n, rfl⟩
    simp only [finNatWithTop_evenSeq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio] at hmem
    obtain ⟨k, hk, hkn⟩ := hmem
    omega

/-- The supremum of `finNatWithTop_evenSeq` in `Order.FiniteOrUniv ℕ` is `⊤` (`ℕ`). -/
theorem finNatWithTop_iSup_evenSeq : (⨆ n, finNatWithTop_evenSeq n) = ⊤ := by
  refine eq_top_iff.mpr ?_
  by_contra hnot
  have hnot_univ : ((⨆ n, finNatWithTop_evenSeq n : FiniteOrUniv ℕ) : Set ℕ) ≠ Set.univ :=
    fun heq ↦ hnot (FiniteOrUniv.coe_le_coe.mp fun x _ ↦ by rw [heq]; trivial)
  have hfin : ((⨆ n, finNatWithTop_evenSeq n : FiniteOrUniv ℕ) : Set ℕ).Finite :=
    (⨆ n, finNatWithTop_evenSeq n).2.resolve_right hnot_univ
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hle : finNatWithTop_evenSeq (M + 1) ≤ ⨆ n, finNatWithTop_evenSeq n :=
    le_iSup finNatWithTop_evenSeq (M + 1)
  have hmem : 2 * (M + 1) ∈ ((⨆ n, finNatWithTop_evenSeq n : FiniteOrUniv ℕ) : Set ℕ) := by
    apply FiniteOrUniv.coe_le_coe.mpr hle
    simp only [finNatWithTop_evenSeq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio]
    exact ⟨M + 1, Nat.lt_succ_self _, rfl⟩
  have hleM := hM hmem
  omega

/-- Meeting `{1}` with `⨆ n, finNatWithTop_evenSeq n` yields `{1}`, whereas meeting `{1}` with
each term `finNatWithTop_evenSeq n` yields `⊥`. -/
theorem finNatWithTop_singleton_one_inf_evenSeq_ne :
    let x : FiniteOrUniv ℕ := FiniteOrUniv.singleton 1
    x ⊓ (⨆ n, finNatWithTop_evenSeq n) ≠ ⨆ n, x ⊓ finNatWithTop_evenSeq n := by
  intro x
  rw [finNatWithTop_iSup_evenSeq, inf_top_eq]
  have hzero : ∀ n, x ⊓ finNatWithTop_evenSeq n = ⊥ := by
    intro n
    rw [← FiniteOrUniv.coe_inj, FiniteOrUniv.coe_inf, FiniteOrUniv.coe_bot]
    ext a
    simp only [x, FiniteOrUniv.coe_singleton, finNatWithTop_evenSeq, Finset.coe_image,
      Finset.coe_range, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl ⟨k, _, h2k⟩
    omega
  simp_rw [hzero, iSup_const]
  intro heq
  have h1 : (1 : ℕ) ∈ (x : Set ℕ) := Set.mem_singleton 1
  rw [heq, FiniteOrUniv.coe_bot] at h1
  exact h1

/-! ### 2. Failure of Coordinate Isolation in Uncountable `𝒫(ℕ)` -/

/-- **Failure of `lem:isolation` without countability (Section 6, paragraph 2)**: in the powerset
lattice `Set ℕ`, let `p n = Set.Iio n` and let `S = {A : Set ℕ | A.Infinite}`. Then `p` is
ascending with `⨆ n, p n = Set.univ`, `S` is nonempty, yet no `t ∈ S` is isolated by any finite
meet coordinate `p m`. -/
theorem powersetNat_no_meet_coordinate_isolation :
    let p : ℕ → Set ℕ := fun n ↦ Set.Iio n
    let S : Set (Set ℕ) := {A : Set ℕ | A.Infinite}
    Monotone p ∧ (⨆ n, p n) = Set.univ ∧ S.Nonempty ∧
      ∀ t ∈ S, ∀ m : ℕ, {y ∈ S | y ⊓ p m = t ⊓ p m} ≠ {t} := by
  intro p S
  refine ⟨fun m n hmn ↦ Set.Iio_subset_Iio hmn, ?_, ⟨Set.univ, Set.infinite_univ⟩, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  · intro t ht m heq
    by_cases hm : m ∈ t
    · let y : Set ℕ := t \ {m}
      have hyS : y ∈ S := ht.sdiff (Set.finite_singleton m)
      have hym : y ⊓ p m = t ⊓ p m := by
        ext k
        simp only [y, p, mem_inter_iff, mem_sdiff, mem_singleton_iff, mem_Iio]
        constructor
        · rintro ⟨⟨hkt, _⟩, hkm⟩
          exact ⟨hkt, hkm⟩
        · rintro ⟨hkt, hkm⟩
          exact ⟨⟨hkt, Nat.ne_of_lt hkm⟩, hkm⟩
      have hy_mem : y ∈ ({z ∈ S | z ⊓ p m = t ⊓ p m} : Set (Set ℕ)) := ⟨hyS, hym⟩
      rw [heq, mem_singleton_iff] at hy_mem
      have hm_not : m ∉ y := fun h ↦ h.2 rfl
      rw [hy_mem] at hm_not
      exact hm_not hm
    · let y : Set ℕ := insert m t
      have hyS : y ∈ S := ht.mono (Set.subset_insert m t)
      have hym : y ⊓ p m = t ⊓ p m := by
        ext k
        simp only [y, p, mem_inter_iff, mem_insert_iff, mem_Iio]
        constructor
        · rintro ⟨rfl | hkt, hkm⟩
          · exact absurd hkm (Nat.lt_irrefl k)
          · exact ⟨hkt, hkm⟩
        · rintro ⟨hkt, hkm⟩
          exact ⟨Or.inr hkt, hkm⟩
      have hy_mem : y ∈ ({z ∈ S | z ⊓ p m = t ⊓ p m} : Set (Set ℕ)) := ⟨hyS, hym⟩
      rw [heq, mem_singleton_iff] at hy_mem
      have hm_mem : m ∈ y := Set.mem_insert m t
      rw [hy_mem] at hm_mem
      exact hm hm_mem

/-- The powerset lattice `Set ℕ` is Scott sober (`QuasiSober` and `T0Space`), showing that
failure of coordinate isolation in uncountable `Set ℕ` does not contradict sobriety. -/
theorem quasiSober_withScott_set_nat : QuasiSober (WithScott (Set ℕ)) :=
  PaperLib.Topology.WithScott.quasiSober_of_isCompactlyGenerated

/-! ### 3. Punctured Intervals Strictly Below `sSup J` in `(ω + 1)²` -/

/-- The countable meet-continuous complete lattice
$(\omega + 1)^2 = \mathbb{N}_\infty \times \mathbb{N}_\infty$ equipped with coordinatewise order. -/
abbrev OmegaPlusOneSq : Type :=
  ℕ∞ × ℕ∞

/-- The canonical embedding of `(m, n) ∈ ℕ × ℕ` into `OmegaPlusOneSq`. -/
def omegaPlusOneSq_ofNatPair (m n : ℕ) : OmegaPlusOneSq :=
  ((m : ℕ∞), (n : ℕ∞))

/-- The top element $r = (\omega, \omega) = (\top, \top)$ of `OmegaPlusOneSq`. -/
def omegaPlusOneSq_top : OmegaPlusOneSq :=
  (⊤, ⊤)

/-- The nonprincipal ideal $J = \mathbb{N}^2$ of finite-coordinate pairs in $(\omega + 1)^2$. -/
def omegaPlusOneSq_finiteIdeal : Order.Ideal OmegaPlusOneSq where
  carrier := {x : OmegaPlusOneSq | x.1 < ⊤ ∧ x.2 < ⊤}
  lower' := fun _ _ hyx ⟨hy1, hy2⟩ ↦
    ⟨lt_of_le_of_lt hyx.1 hy1, lt_of_le_of_lt hyx.2 hy2⟩
  nonempty' :=
    ⟨omegaPlusOneSq_ofNatPair 0 0, ENat.natCast_lt_top 0, ENat.natCast_lt_top 0⟩
  directed' := fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ ↦
    ⟨(max x.1 y.1, max x.2 y.2),
      ⟨max_lt hx1 hy1, max_lt hx2 hy2⟩,
      ⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩⟩

/-- **Sharpness of `lem:puncture` (Section 6, paragraph 3)**: in $K = (\omega + 1)^2$ with
$J = \mathbb{N}^2$, $p_n = (n, n)$, and $r = \bigvee J = (\omega, \omega)$:
(1) `sSup J = r` and `J` is nonprincipal (`¬ J.IsPrincipal`);
(2) for every $m \in \mathbb{N}$, $(\omega, m) \notin J$, $(\omega, m) \ne r$, and
$(\omega, m) \wedge p_m = r \wedge p_m$ (`r` is not isolated outside `J` by any meet coordinate);
(3) for every $s \in J$, the punctured interval $[s, r)$ is NOT contained in $J$ (since
$(\omega, s_2) \in [s, r) \setminus J$);
(4) by contrast, $s_0 = (0, 0)$ and $t_0 = (\omega, 0) < r$ yield a directed punctured interval
$[s_0, t_0) = \{(n, 0) : n \in \mathbb{N}\} \subseteq J$ with $\bigvee [s_0, t_0) = t_0 < r$. -/
theorem omegaPlusOneSq_puncture_sharpness :
    (sSup (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) : OmegaPlusOneSq) =
      omegaPlusOneSq_top ∧
    ¬ omegaPlusOneSq_finiteIdeal.IsPrincipal ∧
    (∀ m : ℕ, ((⊤ : ℕ∞), (m : ℕ∞)) ∉ omegaPlusOneSq_finiteIdeal ∧
      ((⊤ : ℕ∞), (m : ℕ∞)) ≠ omegaPlusOneSq_top ∧
      ((⊤ : ℕ∞), (m : ℕ∞)) ⊓ omegaPlusOneSq_ofNatPair m m =
        omegaPlusOneSq_top ⊓ omegaPlusOneSq_ofNatPair m m) ∧
    (∀ s ∈ omegaPlusOneSq_finiteIdeal,
      ¬ (Set.Ico s omegaPlusOneSq_top ⊆ (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq))) ∧
    (let s₀ : OmegaPlusOneSq := omegaPlusOneSq_ofNatPair 0 0
     let t₀ : OmegaPlusOneSq := (⊤, (0 : ℕ∞))
     s₀ < t₀ ∧ t₀ < omegaPlusOneSq_top ∧
       DirectedOn (· ≤ ·) (Set.Ico s₀ t₀) ∧
       Set.Ico s₀ t₀ = Set.range (fun n : ℕ ↦ omegaPlusOneSq_ofNatPair n 0) ∧
       Set.Ico s₀ t₀ ⊆ (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) ∧
       sSup (Set.Ico s₀ t₀) = t₀) := by
  have htop_iSup : (⊤ : ℕ∞) = ⨆ n : ℕ, (n : ℕ∞) := by
    symm
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    lift c to ℕ using hc.ne
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self c))
      (le_iSup (fun m : ℕ ↦ (m : ℕ∞)) (c + 1))
  have hsupJ : sSup (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) = omegaPlusOneSq_top := by
    refine le_antisymm le_top (Prod.le_def.mpr ⟨?_, ?_⟩)
    · calc
        (⊤ : ℕ∞) = ⨆ n : ℕ, (n : ℕ∞) := htop_iSup
        _ ≤ (sSup (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq)).1 := by
          refine iSup_le fun n ↦ ?_
          have hmem :
              omegaPlusOneSq_ofNatPair n 0 ∈ (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) :=
            ⟨ENat.natCast_lt_top n, ENat.natCast_lt_top 0⟩
          exact (le_sSup hmem).1
    · calc
        (⊤ : ℕ∞) = ⨆ n : ℕ, (n : ℕ∞) := htop_iSup
        _ ≤ (sSup (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq)).2 := by
          refine iSup_le fun n ↦ ?_
          have hmem :
              omegaPlusOneSq_ofNatPair 0 n ∈ (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) :=
            ⟨ENat.natCast_lt_top 0, ENat.natCast_lt_top n⟩
          exact (le_sSup hmem).2
  have hnp : ¬ omegaPlusOneSq_finiteIdeal.IsPrincipal := by
    intro hp
    rcases (Ideal.isPrincipal_iff _).mp hp with ⟨x, hx⟩
    have hpx :
        sSup ((Ideal.principal x : Ideal OmegaPlusOneSq) : Set OmegaPlusOneSq) = x :=
      le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup Ideal.mem_principal_self)
    have hx_top : x = omegaPlusOneSq_top := by
      rw [← hpx, ← hx, hsupJ]
    have htop_mem : omegaPlusOneSq_top ∈ omegaPlusOneSq_finiteIdeal := by
      rw [hx, hx_top]
      exact Ideal.mem_principal_self
    exact lt_irrefl (⊤ : ℕ∞) htop_mem.1
  refine ⟨hsupJ, hnp, ?_, ?_, ?_⟩
  · intro m
    refine ⟨fun h ↦ lt_irrefl (⊤ : ℕ∞) h.1,
      fun heq ↦ (ENat.natCast_lt_top m).ne (congrArg Prod.snd heq), ?_⟩
    exact Prod.ext (by simp [omegaPlusOneSq_ofNatPair, omegaPlusOneSq_top])
      (by simp [omegaPlusOneSq_ofNatPair, omegaPlusOneSq_top])
  · intro s hs hsub
    have hs' : s.1 < ⊤ ∧ s.2 < ⊤ := hs
    let y : OmegaPlusOneSq := (⊤, s.2)
    have hy_mem : y ∈ Set.Ico s omegaPlusOneSq_top := by
      refine ⟨⟨le_top, le_rfl⟩, lt_of_le_of_ne le_top fun heq ↦ ?_⟩
      have h2 : s.2 = ⊤ := congrArg Prod.snd heq
      have hs2 := hs'.2
      rw [h2] at hs2
      exact lt_irrefl (⊤ : ℕ∞) hs2
    have hyJ : y.1 < ⊤ ∧ y.2 < ⊤ := hsub hy_mem
    exact lt_irrefl (⊤ : ℕ∞) hyJ.1
  · dsimp only
    let s₀ : OmegaPlusOneSq := omegaPlusOneSq_ofNatPair 0 0
    let t₀ : OmegaPlusOneSq := (⊤, (0 : ℕ∞))
    have hs₀t₀ : s₀ < t₀ :=
      lt_of_le_of_ne ⟨le_top, le_rfl⟩ fun heq ↦
        (ENat.natCast_lt_top 0).ne (congrArg Prod.fst heq)
    have ht₀r : t₀ < omegaPlusOneSq_top :=
      lt_of_le_of_ne le_top fun heq ↦
        (ENat.natCast_lt_top 0).ne (congrArg Prod.snd heq)
    have hIco_eq : Set.Ico s₀ t₀ = Set.range (fun n : ℕ ↦ omegaPlusOneSq_ofNatPair n 0) := by
      ext x
      constructor
      · intro ⟨hx_ge, hx_lt⟩
        have hx2 : x.2 = 0 := le_antisymm hx_lt.le.2 hx_ge.2
        have hx1 : x.1 < ⊤ :=
          lt_of_le_of_ne le_top fun h1 ↦ hx_lt.ne (Prod.ext h1 hx2)
        rcases x with ⟨x1, x2⟩
        dsimp at hx1 hx2
        lift x1 to ℕ using hx1.ne
        exact ⟨x1, Prod.ext rfl hx2.symm⟩
      · rintro ⟨n, rfl⟩
        refine ⟨⟨bot_le, le_rfl⟩, lt_of_le_of_ne ⟨le_top, le_rfl⟩ fun heq ↦ ?_⟩
        exact (ENat.natCast_lt_top n).ne (congrArg Prod.fst heq)
    have hIco_sub : Set.Ico s₀ t₀ ⊆ (omegaPlusOneSq_finiteIdeal : Set OmegaPlusOneSq) := by
      rw [hIco_eq]
      rintro _ ⟨n, rfl⟩
      exact ⟨ENat.natCast_lt_top n, ENat.natCast_lt_top 0⟩
    have hIco_dir : DirectedOn (· ≤ ·) (Set.Ico s₀ t₀) := by
      intro x hx y hy
      obtain ⟨z, hzJ, hxz, hyz⟩ :=
        omegaPlusOneSq_finiteIdeal.directed x (hIco_sub hx) y (hIco_sub hy)
      refine ⟨x ⊔ y, ⟨le_trans hx.1 le_sup_left, lt_of_le_of_ne (sup_le hx.2.le hy.2.le) ?_⟩,
        le_sup_left, le_sup_right⟩
      intro heq
      have ht₀J : t₀ ∈ omegaPlusOneSq_finiteIdeal :=
        heq ▸ omegaPlusOneSq_finiteIdeal.lower (sup_le hxz hyz) hzJ
      have ht₀J' : t₀.1 < ⊤ ∧ t₀.2 < ⊤ := ht₀J
      exact lt_irrefl (⊤ : ℕ∞) ht₀J'.1
    have hsup_Ico : sSup (Set.Ico s₀ t₀) = t₀ := by
      refine le_antisymm (sSup_le fun _ hx ↦ hx.2.le) (Prod.le_def.mpr ⟨?_, bot_le⟩)
      calc
        (⊤ : ℕ∞) = ⨆ n : ℕ, (n : ℕ∞) := htop_iSup
        _ ≤ (sSup (Set.Ico s₀ t₀)).1 := by
          refine iSup_le fun n ↦ ?_
          have hmem : omegaPlusOneSq_ofNatPair n 0 ∈ Set.Ico s₀ t₀ := by
            rw [hIco_eq]
            exact ⟨n, rfl⟩
          exact (le_sSup hmem).1
    exact ⟨hs₀t₀, ht₀r, hIco_dir, hIco_eq, hIco_sub, hsup_Ico⟩

end Papers.arxiv_2609_19612
