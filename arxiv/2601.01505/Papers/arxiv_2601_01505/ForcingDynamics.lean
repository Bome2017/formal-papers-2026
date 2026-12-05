module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2601_01505.RandomFixedPoint

import PaperLib.Dynamics.Topological.Recurrence
import PaperLib.Dynamics.Topological.SubsystemSpace
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import TauCeti.Topology.Continuum

/-!
# Periodic and Chaotic Forcing in the Skew-Product Regime

This module formalizes Theorems 4 and 5 of Section 3.3.1 (`\label{Sec:Skew}`, `main.tex`,
lines 486–549) of Ioffredi, Marmi, and Tanzi (`arXiv:2601.01505v2`):

1. **Theorem 4 (Periodic Forcing, `main.tex`, lines 540–542)**:
   `periodic_forcing_exact_orbit` proves that if $\pmb{\lambda} \in \hat{I}$ is periodic of
   period $p \ge 1$, then $x(\pmb{\lambda})$ generates a $p$-periodic forced trajectory
   $n \mapsto x(\hat{T}^n(\pmb{\lambda}))$ (with minimal positive period $p$ whenever
   $n \mapsto \lambda_{2,n}$ has minimal positive period $p$ and $\omega_1 \in [0, 1)$);
   `periodic_forcing_asymptotic` proves that every initial leverage $\lambda_{1,0} \in [1, \infty)$
   converges asymptotically to this periodic orbit; `stdParams_periodic_forcing_witness`
   witnesses Theorem 4 non-vacuously at the paper's standard parameters (`stdParams`,
   $\omega_1 = \omega_2 = 1/2$, $I = [1, 100]$); and `periodic_forcing_of_isPeriodicPt` lifts any
   one-sided periodic point $y_0 \in I$ of $T$ of period $p > 0$ to a $p$-periodic bi-infinite
   orbit $\pmb{\lambda} \in \hat{I}$ with $\lambda_{2,0} = y_0$ and deduces period preservation
   and global convergence.
2. **Theorem 5 (Chaotic Forcing, `main.tex`, lines 543–547)**:
   `naturalExt_isTopologicallyTransitive` proves that topological transitivity of $T$ on a
   continuous surjective invariant set $J$ lifts to $\hat{T}$ on $\hat{J}$;
   `chaotic_forcing_graph_isTopologicallyTransitive` proves topological transitivity on the
   invariant graph $\{(\pmb{\lambda}, x(\pmb{\lambda})) : \pmb{\lambda} \in \hat{J}\}$;
   `connectedSpace_naturalExt_of_isCompact_isConnected` proves connectedness of $\hat{J}$ when $J$
   is compact and connected via inverse-limit truncation and
   `TauCeti.isConnected_iInter_of_directed`;
   `nonempty_interior_range_randomFixedPoint_of_isConnected_subset` /
   `nonempty_interior_range_randomFixedPoint_of_connected` together with
   `chaotic_forcing_dense_orbit_on_open`, `chaotic_forcing_dense_orbit_on_Icc`, and
   `chaotic_forcing_dense_orbit_on_finUnion_Icc` prove that when $J = [a, b]$ or a nonempty
   finite union $J = \bigcup_{k=1}^m [a_k, b_k] \subseteq [1, M_2]$ of pairwise disjoint
   non-degenerate compact intervals ($a_k < b_k$, $M_2 < 1 + \gamma$, $A(M_2) \le 1$) is
   invariant, continuous, and topologically transitive under $T$ (with surjectivity deduced
   automatically, as in `chaotic_forcing_dense_orbit_on_open` for general compact invariant
   sets), $U = \mathrm{interior}(x(\hat{J})) \subseteq [1, \infty)$ is nonempty and there exists
   $\pmb{\lambda}^* \in \hat{J}$ whose forced orbit
   $\{f^n_{\pmb{\lambda}^*}(\lambda_{1,0}) : n \in \mathbb{N}\}$ is dense in $U$ for every
   $\lambda_{1,0} \in [1, \infty)$; and `chaotic_forcing_open_set_meeting` shows that any two
   nonempty open subsets $V_1, V_2 \subseteq U$ are connected by a uniform-time forced transition.

## Main declarations

- `periodic_forcing_exact_orbit`, `periodic_forcing_asymptotic`,
  `stdParams_periodic_forcing_witness`, `periodic_forcing_of_isPeriodicPt`: Theorem 4
  (Periodic Forcing), one-sided periodic lift, and standard-parameter witness.
- `naturalExt_isTopologicallyTransitive`, `chaotic_forcing_graph_isTopologicallyTransitive`,
  `connectedSpace_naturalExt_of_isCompact_isConnected`,
  `nonempty_interior_range_randomFixedPoint_of_isConnected_subset`,
  `nonempty_interior_range_randomFixedPoint_of_connected`, `chaotic_forcing_dense_orbit_on_open`,
  `chaotic_forcing_dense_orbit_on_Icc`, `chaotic_forcing_dense_orbit_on_finUnion_Icc`,
  `chaotic_forcing_open_set_meeting`: Theorem 5 (Chaotic Forcing).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), Section 3.3.1
(`\label{Sec:Skew}`, lines 486–549).

## Formalization notes

- None.
-/

namespace Papers.arxiv_2601_01505

open Filter Topology

@[expose] public section

/-! ### Theorem 4: Periodic Forcing (`main.tex`, lines 540–542) -/

private lemma shift_iterate_step_eq (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) (m : ℕ) :
    fiberMap p ω₁ (η.1 (m : ℤ))
        (randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[m] η).1) =
      randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[m + 1] η).1 := by
  have hinv := randomFixedPoint_invariance p hω0 hω1 hM₂ hI ((naturalExtShift p ω₂ I)^[m] η)
  have h0 : ((naturalExtShift p ω₂ I)^[m] η).1 0 = η.1 (m : ℤ) := by
    rw [naturalExtShift_iterate_apply_val, zero_add]
  have hshift :
      (naturalExtShift p ω₂ I ((naturalExtShift p ω₂ I)^[m] η)).1 =
        ((naturalExtShift p ω₂ I)^[m + 1] η).1 :=
    congrArg Subtype.val (Function.iterate_succ_apply' (⇑(naturalExtShift p ω₂ I)) m η).symm
  rw [h0] at hinv
  exact hinv.trans (congrArg (randomFixedPoint p ω₁) hshift)

/-- **Theorem 4 (Periodic Forcing — invariant periodic orbit and period preservation,
`main.tex`, lines 540–542)**:
if the forcing orbit $\pmb{\lambda} \in \hat{I}$ ($I \subseteq [1, M_2]$, $M_2 < 1 + \gamma$) is
periodic of period $p \ge 1$ under $\hat{T}$, then:
1. $x(\pmb{\lambda})$ is a periodic point of $f^p_{\pmb{\lambda}}$
   ($f^p_{\pmb{\lambda}}(x(\pmb{\lambda})) = x(\pmb{\lambda})$) and the forced trajectory
   $n \mapsto x(\hat{T}^n(\pmb{\lambda}))$ is $p$-periodic;
2. if $\omega_1 \in [0, 1)$, then every positive period $q > 0$ of the forced trajectory
   $n \mapsto x(\hat{T}^n(\pmb{\lambda}))$ is also a period of the forcing trajectory
   $n \mapsto \lambda_{2,n}$ (hence both share the exact same least positive period). -/
theorem periodic_forcing_exact_orbit (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) {period : ℕ}
    (hper : Function.IsPeriodicPt (naturalExtShift p ω₂ I) period η) :
    fiberIter p ω₁ η.1 period (randomFixedPoint p ω₁ η.1) = randomFixedPoint p ω₁ η.1 ∧
      Function.Periodic (fun n : ℕ ↦ randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1)
        period ∧
      (∀ q : ℕ, 0 < q →
        Function.Periodic
          (fun n : ℕ ↦ randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) q →
        Function.Periodic (fun n : ℕ ↦ η.1 (n : ℤ)) q) := by
  have hfix_p : fiberIter p ω₁ η.1 period (randomFixedPoint p ω₁ η.1) =
      randomFixedPoint p ω₁ η.1 := by
    rw [fiberIter_randomFixedPoint p hω0 hω1 hM₂ hI η period, hper.eq]
  have hseq_per : Function.Periodic
      (fun n : ℕ ↦ randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) period := by
    intro n
    have hshift_per : (naturalExtShift p ω₂ I)^[n + period] η = (naturalExtShift p ω₂ I)^[n] η := by
      rw [Function.iterate_add_apply (⇑(naturalExtShift p ω₂ I)) n period η, hper.eq]
    exact congrArg (fun ζ : NaturalExt p ω₂ I ↦ randomFixedPoint p ω₁ ζ.1) hshift_per
  refine ⟨hfix_p, hseq_per, fun q _ hq n ↦ ?_⟩
  have hz_pos : 0 < randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1 :=
    (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂
      (fun k ↦ hI (((naturalExtShift p ω₂ I)^[n] η).2 k).1)).1
  have hζ_eq : randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n + q] η).1 =
      randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1 := hq n
  have hsucc_eq : randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n + q + 1] η).1 =
      randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n + 1] η).1 := by
    rw [Nat.add_right_comm n q 1]
    exact hq (n + 1)
  have hstep₁ := shift_iterate_step_eq p hω0 hω1 hM₂ hI η n
  have hstep₂ := shift_iterate_step_eq p hω0 hω1 hM₂ hI η (n + q)
  rw [hζ_eq, hsucc_eq] at hstep₂
  have hstep_eq :
      fiberMap p ω₁ (η.1 ((n + q : ℕ) : ℤ))
          (randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) =
        fiberMap p ω₁ (η.1 (n : ℤ))
          (randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) :=
    hstep₂.trans hstep₁.symm
  have hy₁_lt : η.1 (n : ℤ) < 1 + p.γ := lt_of_le_of_lt (hI (η.2 (n : ℤ)).1).2 hM₂
  have hy₂_lt : η.1 ((n + q : ℕ) : ℤ) < 1 + p.γ :=
    lt_of_le_of_lt (hI (η.2 ((n + q : ℕ) : ℤ)).1).2 hM₂
  by_contra hne
  rcases lt_trichotomy (η.1 ((n + q : ℕ) : ℤ)) (η.1 (n : ℤ)) with hlt | heq | hgt
  · exact (fiberMap_strictAnti_param p hω0 hω1 hz_pos hy₁_lt hlt).ne' hstep_eq
  · exact hne heq
  · exact (fiberMap_strictAnti_param p hω0 hω1 hz_pos hy₂_lt hgt).ne hstep_eq

/-- **Theorem 4 (Periodic Forcing — global asymptotic convergence, `main.tex`, lines 540–542)**:
every initial leverage $\lambda_{1,0} \in [1, \infty)$ of the forced bank converges
asymptotically to the periodic orbit $n \mapsto x(\hat{T}^n(\pmb{\lambda}))$. -/
theorem periodic_forcing_asymptotic (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    Tendsto
      (fun n : ℕ ↦ |fiberIter p ω₁ η.1 n x₀ -
        randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1|)
      atTop (nhds 0) := by
  have hsync := fiber_synchronization_of_pos p hω0 hω1 hM₂ hI η (lt_of_lt_of_le zero_lt_one hx₀)
    (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun k ↦ hI (η.2 k).1)).1
  refine hsync.congr fun n ↦ ?_
  rw [fiberIter_randomFixedPoint p hω0 hω1 hM₂ hI η n]

/-- Concrete non-vacuity witness for Theorem 4 (`periodic_forcing_exact_orbit` and
`periodic_forcing_asymptotic`) at the paper's standard parameters (`stdParams`,
$\omega_1 = \omega_2 = 1/2$, $I = [1, 100]$). -/
theorem stdParams_periodic_forcing_witness :
    ∃ (yStar : ℝ) (_ : yStar ∈ Set.Icc (1 : ℝ) 100)
      (hfix : singleMap stdParams (1 / 2) yStar = yStar),
      let η : NaturalExt stdParams (1 / 2) (Set.Icc (1 : ℝ) 100) :=
        ⟨fun _ ↦ yStar, fun _ ↦ ⟨‹yStar ∈ Set.Icc (1 : ℝ) 100›, hfix⟩⟩
      Function.IsPeriodicPt (naturalExtShift stdParams (1 / 2) (Set.Icc (1 : ℝ) 100)) 1 η ∧
        ∀ {x₀ : ℝ}, 1 ≤ x₀ →
          Tendsto
            (fun n : ℕ ↦ |fiberIter stdParams (1 / 2) η.1 n x₀ -
              randomFixedPoint stdParams (1 / 2)
                ((naturalExtShift stdParams (1 / 2) (Set.Icc (1 : ℝ) 100))^[n] η).1|)
            atTop (nhds 0) := by
  rcases stdParams_exists_fixedPt with ⟨yStar, hyMem, hfix⟩
  let η : NaturalExt stdParams (1 / 2) (Set.Icc (1 : ℝ) 100) :=
    ⟨fun _ ↦ yStar, fun _ ↦ ⟨hyMem, hfix⟩⟩
  refine ⟨yStar, hyMem, hfix, ?_, ?_⟩
  · ext i; rfl
  · exact fun {x₀} hx₀ ↦
      periodic_forcing_asymptotic stdParams (by norm_num) (by norm_num)
        (by simp only [stdParams_γ]; norm_num) Set.Subset.rfl η hx₀

/-! ### Theorem 5: Chaotic Forcing (`main.tex`, lines 543–547) -/

/-- **Theorem 5 (Chaotic Forcing — topological transitivity of the natural extension,
`main.tex`, lines 543–547)**:
if $T$ restricts to a continuous, surjective, topologically transitive map on an invariant
set $J \subseteq \mathbb{R}$, then $\hat{T} : \hat{J} \to \hat{J}$ is topologically transitive. -/
theorem naturalExt_isTopologicallyTransitive (p : ModelParams) {ω₂ : ℝ} {J : Set ℝ}
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J)
    (hJ_cont : ContinuousOn (singleMap p ω₂) J)
    (hJ_surj : ∀ y ∈ J, ∃ x ∈ J, singleMap p ω₂ x = y)
    (hJ_trans : Dynamics.IsTopologicallyTransitive (hJ_maps.restrict (singleMap p ω₂) J J)) :
    Dynamics.IsTopologicallyTransitive (naturalExtShift p ω₂ J) := by
  let g : J → J := hJ_maps.restrict (singleMap p ω₂) J J
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hJ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rcases hJ_surj y hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let toSub : NaturalExt p ω₂ J → {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    fun η ↦ ⟨fun i ↦ ⟨η.1 i, (η.2 i).1⟩, fun i ↦ Subtype.ext (η.2 i).2⟩
  let ofSub : {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} → NaturalExt p ω₂ J :=
    fun ξ ↦ ⟨fun i ↦ (ξ.1 i).1, fun i ↦ ⟨(ξ.1 i).2, congrArg Subtype.val (ξ.2 i)⟩⟩
  have hcont_toSub : Continuous toSub := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
  have hcont_ofSub : Continuous ofSub := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  intro U V hU_open hU_ne hV_open hV_ne
  rcases hU_ne with ⟨ηU, hηU⟩
  rcases hV_ne with ⟨ηV, hηV⟩
  have hU_pre : IsOpen (ofSub ⁻¹' U) := hU_open.preimage hcont_ofSub
  have hV_pre : IsOpen (ofSub ⁻¹' V) := hV_open.preimage hcont_ofSub
  rw [isOpen_induced_iff] at hU_pre hV_pre
  rcases hU_pre with ⟨U', hU'_open, hU'_eq⟩
  rcases hV_pre with ⟨V', hV'_open, hV'_eq⟩
  have hηU' : (toSub ηU).1 ∈ U' := by
    have : toSub ηU ∈ ofSub ⁻¹' U := by
      change ofSub (toSub ηU) ∈ U
      have heq : ofSub (toSub ηU) = ηU := by ext i; rfl
      rwa [heq]
    rw [← hU'_eq] at this
    exact this
  have hηV' : (toSub ηV).1 ∈ V' := by
    have : toSub ηV ∈ ofSub ⁻¹' V := by
      change ofSub (toSub ηV) ∈ V
      have heq : ofSub (toSub ηV) = ηV := by ext i; rfl
      rwa [heq]
    rw [← hV'_eq] at this
    exact this
  rw [isOpen_pi_iff] at hU'_open hV'_open
  rcases hU'_open (toSub ηU).1 hηU' with ⟨sU, OU, hOU, hsubU⟩
  rcases hV'_open (toSub ηV).1 hηV' with ⟨sV, OV, hOV, hsubV⟩
  let M : ℕ := (sU ∪ sV).sup Int.natAbs
  have hM_bound : ∀ i ∈ sU ∪ sV, -(M : ℤ) ≤ i ∧ i ≤ (M : ℤ) := by
    intro i hi
    have habs : i.natAbs ≤ M := Finset.le_sup hi
    have habs_z : (i.natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr habs
    rcases le_total 0 i with hi0 | hi0
    · rw [Int.ofNat_natAbs_of_nonneg hi0] at habs_z
      exact ⟨by linarith, habs_z⟩
    · rw [Int.ofNat_natAbs_of_nonpos hi0] at habs_z
      exact ⟨by linarith, by linarith⟩
  let W₁ : Set J := ⋂ k ∈ Finset.range (2 * M + 1),
    g^[k] ⁻¹' (if hk : (-(M : ℤ) + (k : ℤ)) ∈ sU then OU (-(M : ℤ) + (k : ℤ)) else Set.univ)
  let W₂ : Set J := ⋂ k ∈ Finset.range (2 * M + 1),
    g^[k] ⁻¹' (if hk : (-(M : ℤ) + (k : ℤ)) ∈ sV then OV (-(M : ℤ) + (k : ℤ)) else Set.univ)
  have hW₁_open : IsOpen W₁ := by
    refine isOpen_biInter_finset fun k _ ↦ ?_
    split_ifs with hk
    · exact (hOU _ hk).1.preimage (hg_cont.iterate k)
    · exact isOpen_univ
  have hW₂_open : IsOpen W₂ := by
    refine isOpen_biInter_finset fun k _ ↦ ?_
    split_ifs with hk
    · exact (hOV _ hk).1.preimage (hg_cont.iterate k)
    · exact isOpen_univ
  have hiter_toSub : ∀ (η : NaturalExt p ω₂ J) (i : ℤ) (k : ℕ),
      g^[k] ((toSub η).1 i) = (toSub η).1 (i + (k : ℤ)) := by
    intro η i k
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, (toSub η).2 i, ih]
      push_cast
      ring_nf
  have hW₁_ne : W₁.Nonempty := by
    refine ⟨(toSub ηU).1 (-(M : ℤ)), Set.mem_biInter fun k _ ↦ ?_⟩
    rw [Set.mem_preimage, hiter_toSub]
    split_ifs with hk
    · exact (hOU _ hk).2
    · trivial
  have hW₂_ne : W₂.Nonempty := by
    refine ⟨(toSub ηV).1 (-(M : ℤ)), Set.mem_biInter fun k _ ↦ ?_⟩
    rw [Set.mem_preimage, hiter_toSub]
    split_ifs with hk
    · exact (hOV _ hk).2
    · trivial
  rcases hJ_trans W₁ W₂ hW₁_open hW₁_ne hW₂_open hW₂_ne with ⟨m, u, huW₁, huW₂⟩
  rcases huW₁ with ⟨u₀, hu₀W₁, rfl⟩
  choose pre hpre using hg_surj
  let back : ℕ → J := Nat.rec u₀ (fun _ prev ↦ pre prev)
  have hback_zero : back 0 = u₀ := rfl
  have hback_succ : ∀ k : ℕ, g (back (k + 1)) = back k := fun k ↦ hpre (back k)
  let seq : ℤ → J := fun i ↦
    match i with
    | Int.ofNat k => g^[k] u₀
    | Int.negSucc k => back (k + 1)
  have hseq_coh : ∀ i : ℤ, g (seq i) = seq (i + 1) := by
    intro i
    cases i with
    | ofNat k =>
      change g (g^[k] u₀) = g^[k + 1] u₀
      rw [← Function.iterate_succ_apply' g k]
    | negSucc k =>
      cases k with
      | zero =>
        change g (back (0 + 1)) = g^[0] u₀
        rw [hback_succ 0, hback_zero, Function.iterate_zero_apply]
      | succ k =>
        have hidx : (Int.negSucc (k + 1) + 1) = Int.negSucc k := by omega
        rw [hidx]
        exact hback_succ (k + 1)
  let η₀ : NaturalExt p ω₂ J := ⟨fun i ↦ (seq i).1, fun i ↦
    ⟨(seq i).2, congrArg Subtype.val (hseq_coh i)⟩⟩
  have hη₀_nonneg : ∀ k : ℕ, (toSub η₀).1 (k : ℤ) = g^[k] u₀ := fun _ ↦ rfl
  let η₁ : NaturalExt p ω₂ J := (naturalExtShift p ω₂ J)^[M] η₀
  have hη₁_mem : η₁ ∈ U := by
    have h1 : (toSub η₁).1 ∈ U' := by
      refine hsubU fun i hi ↦ ?_
      have hb := hM_bound i (Finset.mem_union_left _ hi)
      have hk_nonneg : 0 ≤ i + (M : ℤ) := by linarith [hb.1]
      set k : ℕ := (i + (M : ℤ)).toNat
      have hk_cast : (k : ℤ) = i + (M : ℤ) := Int.toNat_of_nonneg hk_nonneg
      have hk_lt : k < 2 * M + 1 := by omega
      have hu_k := Set.mem_iInter₂.mp hu₀W₁ k (Finset.mem_range.mpr hk_lt)
      rw [Set.mem_preimage] at hu_k
      have hidx_eq : -(M : ℤ) + (k : ℤ) = i := by linarith
      have hval_eq : (toSub η₁).1 i = g^[k] u₀ := by
        have : (toSub η₁).1 i = (toSub η₀).1 (k : ℤ) := by
          ext
          simp [η₁, toSub, hk_cast]
        rw [this, hη₀_nonneg]
      rw [hval_eq]
      split_ifs at hu_k with hk
      · exact hidx_eq ▸ hu_k
      · exact absurd (hidx_eq ▸ hi) hk
    have h2 : toSub η₁ ∈ ofSub ⁻¹' U := by
      rw [← hU'_eq]
      exact h1
    change ofSub (toSub η₁) ∈ U at h2
    have heq : ofSub (toSub η₁) = η₁ := by ext i; rfl
    rwa [heq] at h2
  let η₂ : NaturalExt p ω₂ J := (naturalExtShift p ω₂ J)^[m] η₁
  have hη₂_mem : η₂ ∈ V := by
    have h1 : (toSub η₂).1 ∈ V' := by
      refine hsubV fun i hi ↦ ?_
      have hb := hM_bound i (Finset.mem_union_right _ hi)
      have hk_nonneg : 0 ≤ i + (M : ℤ) := by linarith [hb.1]
      set k : ℕ := (i + (M : ℤ)).toNat
      have hk_cast : (k : ℤ) = i + (M : ℤ) := Int.toNat_of_nonneg hk_nonneg
      have hk_lt : k < 2 * M + 1 := by omega
      have hu_k := Set.mem_iInter₂.mp huW₂ k (Finset.mem_range.mpr hk_lt)
      rw [Set.mem_preimage] at hu_k
      have hidx_eq : -(M : ℤ) + (k : ℤ) = i := by linarith
      have hval_eq : (toSub η₂).1 i = g^[k] (g^[m] u₀) := by
        have hstep_idx : i + (m : ℤ) + (M : ℤ) = ((k + m : ℕ) : ℤ) := by
          push_cast; linarith
        have : (toSub η₂).1 i = (toSub η₀).1 ((k + m : ℕ) : ℤ) := by
          ext
          simp [η₂, η₁, toSub, hstep_idx]
        rw [this, hη₀_nonneg, Function.iterate_add_apply]
      rw [hval_eq]
      split_ifs at hu_k with hk
      · exact hidx_eq ▸ hu_k
      · exact absurd (hidx_eq ▸ hi) hk
    have h2 : toSub η₂ ∈ ofSub ⁻¹' V := by
      rw [← hV'_eq]
      exact h1
    change ofSub (toSub η₂) ∈ V at h2
    have heq : ofSub (toSub η₂) = η₂ := by ext i; rfl
    rwa [heq] at h2
  exact ⟨m, η₂, ⟨η₁, hη₁_mem, rfl⟩, hη₂_mem⟩

/-- **Theorem 5 (Chaotic Forcing — topological transitivity on the invariant graph,
`main.tex`, lines 543–547)**:
the skew-product map restricted to the invariant graph
$\{(\pmb{\lambda}, x(\pmb{\lambda})) : \pmb{\lambda} \in \hat{J}\}$ is topologically
transitive whenever $\hat{T}$ is topologically transitive on $\hat{J}$. -/
theorem chaotic_forcing_graph_isTopologicallyTransitive (p : ModelParams) {ω₁ ω₂ M₂ : ℝ}
    {J : Set ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J)
    (hJ_cont : ContinuousOn (singleMap p ω₂) J)
    (hJ_surj : ∀ y ∈ J, ∃ x ∈ J, singleMap p ω₂ x = y)
    (hJ_trans : Dynamics.IsTopologicallyTransitive (hJ_maps.restrict (singleMap p ω₂) J J)) :
    let graphMap : NaturalExt p ω₂ J → NaturalExt p ω₂ J × ℝ :=
      fun η ↦ (η, randomFixedPoint p ω₁ η.1)
    let skewOnGraph : Set.range graphMap → Set.range graphMap :=
      fun z ↦ ⟨graphMap (naturalExtShift p ω₂ J z.1.1),
        ⟨naturalExtShift p ω₂ J z.1.1, rfl⟩⟩
    Dynamics.IsTopologicallyTransitive skewOnGraph := by
  intro graphMap skewOnGraph
  have htr_hat := naturalExt_isTopologicallyTransitive p hJ_maps hJ_cont hJ_surj hJ_trans
  have hcont_x : Continuous (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1) :=
    continuous_randomFixedPoint p hω0 hω1 hM₂ hJ_sub
  let e : NaturalExt p ω₂ J → Set.range graphMap := fun η ↦ ⟨graphMap η, ⟨η, rfl⟩⟩
  have he_cont : Continuous e :=
    Continuous.subtype_mk (continuous_id.prodMk hcont_x) _
  intro U V hU_open hU_ne hV_open hV_ne
  have hU'_open : IsOpen (e ⁻¹' U) := hU_open.preimage he_cont
  have hV'_open : IsOpen (e ⁻¹' V) := hV_open.preimage he_cont
  have hU'_ne : (e ⁻¹' U).Nonempty := by
    rcases hU_ne with ⟨⟨⟨η, y⟩, ⟨η', hη'⟩⟩, hzU⟩
    have hy : graphMap η' = (η, y) := hη'
    have hη_eq : η' = η := congrArg Prod.fst hy
    subst hη_eq
    refine ⟨η', ?_⟩
    change e η' ∈ U
    have he_eq : e η' = ⟨(η', y), ⟨η', hη'⟩⟩ := Subtype.ext hη'
    rw [he_eq]
    exact hzU
  have hV'_ne : (e ⁻¹' V).Nonempty := by
    rcases hV_ne with ⟨⟨⟨η, y⟩, ⟨η', hη'⟩⟩, hzV⟩
    have hy : graphMap η' = (η, y) := hη'
    have hη_eq : η' = η := congrArg Prod.fst hy
    subst hη_eq
    refine ⟨η', ?_⟩
    change e η' ∈ V
    have he_eq : e η' = ⟨(η', y), ⟨η', hη'⟩⟩ := Subtype.ext hη'
    rw [he_eq]
    exact hzV
  rcases htr_hat (e ⁻¹' U) (e ⁻¹' V) hU'_open hU'_ne hV'_open hV'_ne with
    ⟨n, _, ⟨η, hηU, rfl⟩, hηV⟩
  have hiter_comm : ∀ k : ℕ,
      skewOnGraph^[k] (e η) = e ((naturalExtShift p ω₂ J)^[k] η) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  refine ⟨n, skewOnGraph^[n] (e η), ⟨e η, hηU, rfl⟩, ?_⟩
  rw [hiter_comm]
  exact hηV

/-- Non-constancy and nonemptiness of the interior $U = \mathrm{interior}(x(\hat{J}))$
whenever some connected subset $S \subseteq \hat{J}$ contains two trajectories
$\pmb{\lambda}_1, \pmb{\lambda}_2 \in S$ with $\lambda_{1,2,-1} \ne \lambda_{2,2,-1}$. -/
theorem nonempty_interior_range_randomFixedPoint_of_isConnected_subset (p : ModelParams)
    {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    {S : Set (NaturalExt p ω₂ J)} (hS_conn : IsConnected S)
    {η₁ η₂ : NaturalExt p ω₂ J} (hη₁S : η₁ ∈ S) (hη₂S : η₂ ∈ S)
    (hne : η₁.1 (-1) ≠ η₂.1 (-1)) :
    (interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))).Nonempty := by
  let xMap : NaturalExt p ω₂ J → ℝ := fun η ↦ randomFixedPoint p ω₁ η.1
  have hx_cont : Continuous xMap := continuous_randomFixedPoint p hω0 hω1 hM₂ hJ_sub
  have hopen_of_preconn_not_sub :
      ∀ {T : Set (NaturalExt p ω₂ J)}, IsPreconnected T → ¬ (xMap '' T).Subsingleton →
        (interior (Set.range xMap)).Nonempty := by
    intro T hT hnot_sub
    rw [Set.not_subsingleton_iff] at hnot_sub
    rcases hnot_sub with ⟨a, ha, b, hb, hab⟩
    have himg_preconn : IsPreconnected (xMap '' T) :=
      hT.image xMap hx_cont.continuousOn
    have himg_sub : xMap '' T ⊆ Set.range xMap := Set.image_subset_range xMap T
    rcases lt_trichotomy a b with hlt | heq | hgt
    · refine ⟨(a + b) / 2, mem_interior.mpr ⟨Set.Ioo a b, ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩⟩
      exact (Set.Ioo_subset_Icc_self.trans (himg_preconn.Icc_subset ha hb)).trans himg_sub
    · exact absurd heq hab
    · refine ⟨(b + a) / 2, mem_interior.mpr ⟨Set.Ioo b a, ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩⟩
      exact (Set.Ioo_subset_Icc_self.trans (himg_preconn.Icc_subset hb ha)).trans himg_sub
  by_cases hS_sub : (xMap '' S).Subsingleton
  · apply hopen_of_preconn_not_sub
      (hS_conn.isPreconnected.image _ (naturalExtShift p ω₂ J).symm.continuous.continuousOn)
    intro hS'_sub
    set ζ₁ := (naturalExtShift p ω₂ J).symm η₁
    set ζ₂ := (naturalExtShift p ω₂ J).symm η₂
    have hζ₁_mem : xMap ζ₁ ∈ xMap '' ((naturalExtShift p ω₂ J).symm '' S) :=
      ⟨ζ₁, ⟨η₁, hη₁S, rfl⟩, rfl⟩
    have hζ₂_mem : xMap ζ₂ ∈ xMap '' ((naturalExtShift p ω₂ J).symm '' S) :=
      ⟨ζ₂, ⟨η₂, hη₂S, rfl⟩, rfl⟩
    have heq_ζ : xMap ζ₁ = xMap ζ₂ := hS'_sub hζ₁_mem hζ₂_mem
    have heq_η : xMap η₁ = xMap η₂ :=
      hS_sub ⟨η₁, hη₁S, rfl⟩ ⟨η₂, hη₂S, rfl⟩
    have hinv₁ : fiberMap p ω₁ (ζ₁.1 0) (xMap ζ₁) = xMap η₁ := by
      have := randomFixedPoint_invariance p hω0 hω1 hM₂ hJ_sub ζ₁
      simpa [xMap, ζ₁] using this
    have hinv₂ : fiberMap p ω₁ (ζ₂.1 0) (xMap ζ₂) = xMap η₂ := by
      have := randomFixedPoint_invariance p hω0 hω1 hM₂ hJ_sub ζ₂
      simpa [xMap, ζ₂] using this
    have hζ₁_0 : ζ₁.1 0 = η₁.1 (-1) := by simp [ζ₁]
    have hζ₂_0 : ζ₂.1 0 = η₂.1 (-1) := by simp [ζ₂]
    rw [hζ₁_0] at hinv₁
    rw [hζ₂_0, ← heq_ζ, ← heq_η] at hinv₂
    have hc_pos : 0 < xMap ζ₁ :=
      (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun k ↦ hJ_sub (ζ₁.2 k).1)).1
    have hy₁_lt : η₁.1 (-1) < 1 + p.γ := lt_of_le_of_lt (hJ_sub (η₁.2 (-1)).1).2 hM₂
    have hy₂_lt : η₂.1 (-1) < 1 + p.γ := lt_of_le_of_lt (hJ_sub (η₂.2 (-1)).1).2 hM₂
    rcases lt_trichotomy (η₁.1 (-1)) (η₂.1 (-1)) with hlt | heq | hgt
    · exact (fiberMap_strictAnti_param p hω0 hω1 hc_pos hy₂_lt hlt).ne (hinv₂.trans hinv₁.symm)
    · exact hne heq
    · exact (fiberMap_strictAnti_param p hω0 hω1 hc_pos hy₁_lt hgt).ne (hinv₁.trans hinv₂.symm)
  · exact hopen_of_preconn_not_sub hS_conn.isPreconnected hS_sub

/-- Non-constancy and nonemptiness of the interior $U = \mathrm{interior}(x(\hat{J}))$
whenever $\hat{J}$ is connected and $J$ contains at least two distinct points. -/
theorem nonempty_interior_range_randomFixedPoint_of_connected (p : ModelParams)
    {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J)
    (hJ_surj : ∀ y ∈ J, ∃ x ∈ J, singleMap p ω₂ x = y)
    (hExt_conn : ConnectedSpace (NaturalExt p ω₂ J))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ J) (hy₂ : y₂ ∈ J) (hne : y₁ ≠ y₂) :
    (interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))).Nonempty := by
  let g : J → J := hJ_maps.restrict (singleMap p ω₂) J J
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rcases hJ_surj y hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  choose pre hpre using hg_surj
  have hex_at_neg1 : ∀ y ∈ J, ∃ η : NaturalExt p ω₂ J, η.1 (-1) = y := by
    intro y hy
    let back : ℕ → J := Nat.rec ⟨y, hy⟩ (fun _ prev ↦ pre prev)
    let seq : ℤ → J := fun i ↦
      match i with
      | Int.ofNat k => g^[k + 1] ⟨y, hy⟩
      | Int.negSucc k => back k
    have hseq_coh : ∀ i : ℤ, g (seq i) = seq (i + 1) := by
      intro i
      cases i with
      | ofNat k =>
        change g (g^[k + 1] ⟨y, hy⟩) = g^[k + 2] ⟨y, hy⟩
        rw [← Function.iterate_succ_apply' g (k + 1)]
      | negSucc k =>
        cases k with
        | zero =>
          change g (back 0) = g^[1] ⟨y, hy⟩
          rfl
        | succ k =>
          have hidx : (Int.negSucc (k + 1) + 1) = Int.negSucc k := by omega
          rw [hidx]
          exact hpre (back k)
    refine ⟨⟨fun i ↦ (seq i).1, fun i ↦ ⟨(seq i).2, congrArg Subtype.val (hseq_coh i)⟩⟩, rfl⟩
  rcases hex_at_neg1 y₁ hy₁ with ⟨η₁, hη₁⟩
  rcases hex_at_neg1 y₂ hy₂ with ⟨η₂, hη₂⟩
  exact nonempty_interior_range_randomFixedPoint_of_isConnected_subset p hω0 hω1 hM₂ hJ_sub
    isConnected_univ (Set.mem_univ η₁) (Set.mem_univ η₂) (by rwa [hη₁, hη₂])

private lemma surjective_of_compact_topologicallyTransitive {T : ℝ → ℝ} {J : Set ℝ}
    (hJ_comp : IsCompact J) (hJ_maps : Set.MapsTo T J J) (hJ_cont : ContinuousOn T J)
    (hJ_trans : Dynamics.IsTopologicallyTransitive (hJ_maps.restrict T J J)) :
    ∀ y ∈ J, ∃ x ∈ J, T x = y := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  let g : J → J := hJ_maps.restrict T J J
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hJ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
  have hrange_closed : IsClosed (Set.range g) := (isCompact_range hg_cont).isClosed
  intro y hy
  by_contra hnot
  let y₀ : J := ⟨y, hy⟩
  have hy_not_mem : y₀ ∉ Set.range g := by
    rintro ⟨⟨x, hx⟩, hgx⟩
    exact hnot ⟨x, hx, congrArg Subtype.val hgx⟩
  let V : Set J := (Set.range g)ᶜ
  have hV_open : IsOpen V := hrange_closed.isOpen_compl
  have hyV : y₀ ∈ V := hy_not_mem
  by_cases hV_nontriv : ∃ z ∈ V, z ≠ y₀
  · rcases hV_nontriv with ⟨z, hzV, hne⟩
    rcases t2_separation hne with ⟨U₁, U₂, hU₁_open, hU₂_open, hzU₁, hyU₂, hdisj⟩
    rcases hJ_trans (V ∩ U₁) (V ∩ U₂) (hV_open.inter hU₁_open) ⟨z, hzV, hzU₁⟩
        (hV_open.inter hU₂_open) ⟨y₀, hyV, hyU₂⟩ with
      ⟨n, _, ⟨w₀, hw₀, rfl⟩, hwV₂⟩
    cases n with
    | zero => exact Set.disjoint_left.mp hdisj hw₀.2 hwV₂.2
    | succ n =>
      rw [Function.iterate_succ_apply'] at hwV₂
      exact hwV₂.1 ⟨g^[n] w₀, rfl⟩
  · by_cases hJ_nontriv : ∃ z : J, z ≠ y₀
    · rcases hJ_nontriv with ⟨z, hne⟩
      have hW_open : IsOpen ({y₀}ᶜ : Set J) := isClosed_singleton.isOpen_compl
      rcases hJ_trans ({y₀}ᶜ) V hW_open ⟨z, hne⟩ hV_open ⟨y₀, hyV⟩ with
        ⟨n, w, ⟨w₀, hw₀, hgw⟩, hwV⟩
      cases n with
      | zero =>
        rw [Function.iterate_zero_apply] at hgw
        have hwy : w = y₀ := by_contra fun hne' ↦ hV_nontriv ⟨w, hwV, hne'⟩
        exact hw₀ (hgw.trans hwy)
      | succ n =>
        rw [Function.iterate_succ_apply'] at hgw
        exact hwV ⟨g^[n] w₀, hgw⟩
    · exact hy_not_mem ⟨y₀, by_contra fun hne' ↦ hJ_nontriv ⟨g y₀, hne'⟩⟩

/-- **Theorem 5 (Chaotic Forcing — dense orbits on an open subset of $[1, \infty)$,
`main.tex`, lines 543–547)**:
if $T$ restricts to a continuous, topologically transitive map on a compact invariant
set $J \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$) and
$U = \mathrm{interior}(x(\hat{J})) \subseteq [1, \infty)$ is nonempty (with $x(\pmb{\lambda})
\ge 1$ on $\hat{J}$), then there exists a forcing trajectory $\pmb{\lambda}^* \in \hat{J}$ such
that for **every** initial leverage $\lambda_{1,0} \in [1, \infty)$ of the forced bank, the
forced orbit $\{f^n_{\pmb{\lambda}^*}(\lambda_{1,0}) : n \in \mathbb{N}\}$ is dense in $U$. -/
theorem chaotic_forcing_dense_orbit_on_open (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hJ_comp : IsCompact J)
    (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J)
    (hJ_cont : ContinuousOn (singleMap p ω₂) J)
    (hJ_trans : Dynamics.IsTopologicallyTransitive (hJ_maps.restrict (singleMap p ω₂) J J))
    (hx_ge_one : ∀ η : NaturalExt p ω₂ J, 1 ≤ randomFixedPoint p ω₁ η.1)
    (hU_ne :
      (interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))).Nonempty) :
    let U := interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))
    U ⊆ Set.Ici (1 : ℝ) ∧
      ∃ ηStar : NaturalExt p ω₂ J, ∀ {x₀ : ℝ}, 1 ≤ x₀ →
        U ⊆ closure (Set.range (fun n : ℕ ↦ fiberIter p ω₁ ηStar.1 n x₀)) := by
  intro U
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases interior_subset hz with ⟨η, rfl⟩
    exact hx_ge_one η
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  let g : J → J := hJ_maps.restrict (singleMap p ω₂) J J
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hJ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
  let toSub : NaturalExt p ω₂ J → {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    fun η ↦ ⟨fun i ↦ ⟨η.1 i, (η.2 i).1⟩, fun i ↦ Subtype.ext (η.2 i).2⟩
  let ofSub : {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} → NaturalExt p ω₂ J :=
    fun ξ ↦ ⟨fun i ↦ (ξ.1 i).1, fun i ↦ ⟨(ξ.1 i).2, congrArg Subtype.val (ξ.2 i)⟩⟩
  have hcont_toSub : Continuous toSub := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
  have hcont_ofSub : Continuous ofSub := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  have hclosed_sub : IsClosed {ξ : ℤ → J | ∀ i : ℤ, g (ξ i) = ξ (i + 1)} := by
    have heq : {ξ : ℤ → J | ∀ i : ℤ, g (ξ i) = ξ (i + 1)} =
        ⋂ i : ℤ, {ξ : ℤ → J | g (ξ i) = ξ (i + 1)} := by ext; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_eq (hg_cont.comp (continuous_apply i)) (continuous_apply _)
  have : CompactSpace {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    isCompact_iff_compactSpace.mp hclosed_sub.isCompact
  let eSub : NaturalExt p ω₂ J ≃ₜ {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun η ↦ by ext i; rfl
      right_inv := fun ξ ↦ by ext i; rfl
      continuous_toFun := hcont_toSub
      continuous_invFun := hcont_ofSub }
  rcases hU_ne with ⟨z₀, hz₀⟩
  rcases interior_subset hz₀ with ⟨ηInit, _⟩
  have : Nonempty {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} := ⟨toSub ηInit⟩
  have hJ_surj : ∀ y ∈ J, ∃ x ∈ J, singleMap p ω₂ x = y :=
    surjective_of_compact_topologicallyTransitive hJ_comp hJ_maps hJ_cont hJ_trans
  have htr_hat := naturalExt_isTopologicallyTransitive p hJ_maps hJ_cont hJ_surj hJ_trans
  let shiftHomeo : {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} ≃ₜ
      {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    (eSub.symm.trans (naturalExtShift p ω₂ J)).trans eSub
  have htr_sub : Dynamics.IsTopologicallyTransitive shiftHomeo := by
    intro W₁ W₂ hW₁_open hW₁_ne hW₂_open hW₂_ne
    have h1_open : IsOpen (toSub ⁻¹' W₁) := hW₁_open.preimage hcont_toSub
    have h2_open : IsOpen (toSub ⁻¹' W₂) := hW₂_open.preimage hcont_toSub
    have h1_ne : (toSub ⁻¹' W₁).Nonempty := by
      rcases hW₁_ne with ⟨ξ, hξ⟩
      refine ⟨ofSub ξ, ?_⟩
      change toSub (ofSub ξ) ∈ W₁
      have heq : toSub (ofSub ξ) = ξ := by ext i; rfl
      rwa [heq]
    have h2_ne : (toSub ⁻¹' W₂).Nonempty := by
      rcases hW₂_ne with ⟨ξ, hξ⟩
      refine ⟨ofSub ξ, ?_⟩
      change toSub (ofSub ξ) ∈ W₂
      have heq : toSub (ofSub ξ) = ξ := by ext i; rfl
      rwa [heq]
    rcases htr_hat (toSub ⁻¹' W₁) (toSub ⁻¹' W₂) h1_open h1_ne h2_open h2_ne with
      ⟨n, _, ⟨η, hη1, rfl⟩, hη2⟩
    have hiter_sub : ∀ k : ℕ,
        shiftHomeo^[k] (toSub η) = toSub ((naturalExtShift p ω₂ J)^[k] η) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        rfl
    refine ⟨n, shiftHomeo^[n] (toSub η), ⟨toSub η, hη1, rfl⟩, ?_⟩
    rw [hiter_sub]
    exact hη2
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hpt_sub : Dynamics.IsPointTransitive shiftHomeo :=
    Dynamics.isTopologicallyTransitive_iff_isPointTransitive.mp htr_sub
  rcases hpt_sub with ⟨ξStar, hξStar⟩
  let ηStar : NaturalExt p ω₂ J := ofSub ξStar
  have hηStar : Dynamics.IsTransitivePoint (naturalExtShift p ω₂ J) ηStar := by
    intro η
    have hmem_cl : toSub η ∈ closure (Set.range (fun k : ℕ ↦ shiftHomeo^[k] ξStar)) :=
      hξStar (toSub η)
    have h_img : ofSub '' Set.range (fun k : ℕ ↦ shiftHomeo^[k] ξStar) =
        Set.range (fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar) := by
      ext ζ
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun k ↦ ?_
      have hiter_of : ∀ m : ℕ,
          ofSub (shiftHomeo^[m] ξStar) = (naturalExtShift p ω₂ J)^[m] ηStar := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply' (⇑shiftHomeo) m ξStar,
            Function.iterate_succ_apply' (⇑(naturalExtShift p ω₂ J)) m ηStar, ← ih]
          ext i; rfl
      rw [hiter_of k]
    have hof_mem :
        ofSub (toSub η) ∈ closure (ofSub '' Set.range (fun k : ℕ ↦ shiftHomeo^[k] ξStar)) :=
      image_closure_subset_closure_image hcont_ofSub ⟨toSub η, hmem_cl, rfl⟩
    have heq : ofSub (toSub η) = η := by ext i; rfl
    rwa [heq, h_img] at hof_mem
  refine ⟨ηStar, fun {x₀} hx₀ z hzU ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hU_open : IsOpen U := isOpen_interior
  let V : Set ℝ := U ∩ Metric.ball z (ε / 2)
  have hV_open : IsOpen V := hU_open.inter Metric.isOpen_ball
  let xMap : NaturalExt p ω₂ J → ℝ := fun η ↦ randomFixedPoint p ω₁ η.1
  have hx_cont : Continuous xMap := continuous_randomFixedPoint p hω0 hω1 hM₂ hJ_sub
  have hpreV_open : IsOpen (xMap ⁻¹' V) := hV_open.preimage hx_cont
  have hpreV_ne : (xMap ⁻¹' V).Nonempty := by
    rcases interior_subset hzU with ⟨ηz, rfl⟩
    exact ⟨ηz, hzU, Metric.mem_ball_self (by linarith)⟩
  have hsync := fiber_synchronization p hω0 hω1 hM₂ hJ_sub ηStar hx₀ (hx_ge_one ηStar)
  rw [Metric.tendsto_atTop] at hsync
  rcases hsync (ε / 2) (by linarith) with ⟨N, hN⟩
  have hfreq : ∃ n ≥ N, (naturalExtShift p ω₂ J)^[n] ηStar ∈ xMap ⁻¹' V := by
    by_contra hall
    push Not at hall
    have hfinite : ((fun n : ℕ ↦ (naturalExtShift p ω₂ J)^[n] ηStar) ⁻¹' (xMap ⁻¹' V)).Finite :=
      Set.finite_lt_nat N |>.subset fun n hn ↦ by
        by_contra hge
        exact hall n (Nat.not_lt.mp hge) hn
    have hsub_cl : xMap ⁻¹' V ⊆ closure (Set.range (fun n : ℕ ↦
        (naturalExtShift p ω₂ J)^[n] ηStar)) :=
      fun x _ ↦ hηStar x
    rcases hpreV_ne with ⟨η₀, hη₀⟩
    have hmem_cl := hsub_cl hη₀
    rw [mem_closure_iff] at hmem_cl
    rcases hmem_cl (xMap ⁻¹' V) hpreV_open hη₀ with ⟨_, hmem1, n, rfl⟩
    have hV_inf : V.Infinite := by
      rcases Metric.isOpen_iff.mp hV_open z ⟨hzU, Metric.mem_ball_self (by linarith)⟩ with
        ⟨δ, hδ, hball⟩
      exact (Set.Ioo_infinite (by linarith : z - δ < z + δ)).mono fun w hw ↦
        hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]))
    have hV_sub_cl : V ⊆ closure (xMap '' ((fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar) ''
        ((fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar) ⁻¹' (xMap ⁻¹' V)))) := by
      intro w hw
      rw [mem_closure_iff]
      intro W hW hwW
      rcases interior_subset hw.1 with ⟨ηw, rfl⟩
      have hw_cl : ηw ∈ closure (Set.range (fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar)) :=
        hηStar ηw
      rw [mem_closure_iff] at hw_cl
      rcases hw_cl (xMap ⁻¹' (W ∩ V)) ((hW.inter hV_open).preimage hx_cont) ⟨hwW, hw⟩ with
        ⟨_, hk1, k, rfl⟩
      exact ⟨xMap ((naturalExtShift p ω₂ J)^[k] ηStar), hk1.1,
        (naturalExtShift p ω₂ J)^[k] ηStar, ⟨k, hk1.2, rfl⟩, rfl⟩
    have hfin_img : (xMap '' ((fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar) ''
        ((fun k : ℕ ↦ (naturalExtShift p ω₂ J)^[k] ηStar) ⁻¹' (xMap ⁻¹' V)))).Finite :=
      (hfinite.image _).image xMap
    rw [hfin_img.isClosed.closure_eq] at hV_sub_cl
    exact hV_inf (hfin_img.subset hV_sub_cl)
  rcases hfreq with ⟨n, hnN, hnV⟩
  refine ⟨fiberIter p ω₁ ηStar.1 n x₀, ⟨n, rfl⟩, ?_⟩
  have h1 :
      dist (fiberIter p ω₁ ηStar.1 n x₀) (xMap ((naturalExtShift p ω₂ J)^[n] ηStar)) < ε / 2 := by
    have hNn := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_abs,
      fiberIter_randomFixedPoint p hω0 hω1 hM₂ hJ_sub ηStar n] at hNn
    exact hNn
  have h2 : dist (xMap ((naturalExtShift p ω₂ J)^[n] ηStar)) z < ε / 2 := hnV.2
  calc
    dist z (fiberIter p ω₁ ηStar.1 n x₀)
        = dist (fiberIter p ω₁ ηStar.1 n x₀) z := dist_comm _ _
    _ ≤ dist (fiberIter p ω₁ ηStar.1 n x₀) (xMap ((naturalExtShift p ω₂ J)^[n] ηStar)) +
          dist (xMap ((naturalExtShift p ω₂ J)^[n] ηStar)) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Theorem 4 (Periodic Forcing — lift from a one-sided periodic point, `main.tex`,
lines 540–542)**:
if $y_0 \in I$ ($I \subseteq [1, M_2]$, $M_2 < 1 + \gamma$) is a periodic point of $T$ of
period $p > 0$ and $T(I) \subseteq I$, then $y_0$ extends to a $p$-periodic bi-infinite orbit
$\pmb{\lambda} \in \hat{I}$ with $\lambda_{2,0} = y_0$, whose forced response
$n \mapsto x(\hat{T}^n(\pmb{\lambda}))$ is $p$-periodic with exact minimal period preservation and
attracts every initial leverage $\lambda_{1,0} \in [1, \infty)$. -/
theorem periodic_forcing_of_isPeriodicPt (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (hI_maps : Set.MapsTo (singleMap p ω₂) I I)
    {y₀ : ℝ} (hy₀ : y₀ ∈ I) {period : ℕ} (hperiod : 0 < period)
    (hper_y : Function.IsPeriodicPt (singleMap p ω₂) period y₀) :
    ∃ η : NaturalExt p ω₂ I,
      η.1 0 = y₀ ∧ Function.IsPeriodicPt (naturalExtShift p ω₂ I) period η ∧
        fiberIter p ω₁ η.1 period (randomFixedPoint p ω₁ η.1) = randomFixedPoint p ω₁ η.1 ∧
        Function.Periodic
          (fun n : ℕ ↦ randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) period ∧
        (∀ q : ℕ, 0 < q →
          Function.Periodic
            (fun n : ℕ ↦ randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1) q →
          Function.Periodic (fun n : ℕ ↦ η.1 (n : ℤ)) q) ∧
        (∀ {x₀ : ℝ}, 1 ≤ x₀ → Tendsto (fun n : ℕ ↦ |fiberIter p ω₁ η.1 n x₀ -
          randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1|) atTop (nhds 0)) := by
  let T := singleMap p ω₂; let idx : ℤ → ℕ := fun i ↦ (i % (period : ℤ)).toNat
  have hidx_cast : ∀ i : ℤ, (idx i : ℤ) = i % (period : ℤ) := fun i ↦
    Int.toNat_of_nonneg (Int.emod_nonneg i (Int.natCast_ne_zero.mpr hperiod.ne'))
  have hiter_mod : ∀ k : ℕ, T^[k % period] y₀ = T^[k] y₀ := fun k ↦ by
    have hdiv : T^[period * (k / period) + k % period] y₀ = T^[k] y₀ := by rw [Nat.div_add_mod]
    rw [← hdiv, add_comm, Function.iterate_add_apply, (hper_y.mul_const (k / period)).eq]
  have hidx_succ : ∀ i : ℤ, idx (i + 1) = (idx i + 1) % period := fun i ↦ Nat.cast_inj.mp (by
    rw [hidx_cast (i + 1), Int.natCast_emod, Nat.cast_add, Nat.cast_one, hidx_cast i]
    conv_lhs => rw [← Int.emod_add_emod i (period : ℤ) 1])
  let η : NaturalExt p ω₂ I := ⟨fun i ↦ T^[idx i] y₀, fun i ↦ ⟨hI_maps.iterate (idx i) hy₀, by
    change T (T^[idx i] y₀) = T^[idx (i + 1)] y₀
    rw [← Function.iterate_succ_apply' T (idx i), hidx_succ i, hiter_mod]⟩⟩
  have hη_per : Function.IsPeriodicPt (naturalExtShift p ω₂ I) period η := by
    ext i; rw [naturalExtShift_iterate_apply_val]
    change T^[idx (i + (period : ℤ))] y₀ = T^[idx i] y₀; simp only [idx, Int.add_emod_right]
  rcases periodic_forcing_exact_orbit p hω0 hω1 hM₂ hI η hη_per with ⟨hfix, hseq, hmin⟩
  exact ⟨η, by change T^[(0 % (period : ℤ)).toNat] y₀ = y₀; simp, hη_per, hfix, hseq, hmin,
    fun {x₀} hx₀ ↦ periodic_forcing_asymptotic p hω0 hω1 hM₂ hI η hx₀⟩

/-- Connectedness of the invertible extension $\hat{J}$ whenever $J \subseteq \mathbb{R}$ is
compact, connected, and invariant under a continuous self-map $T : J \to J$. -/
theorem connectedSpace_naturalExt_of_isCompact_isConnected (p : ModelParams) {ω₂ : ℝ}
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_conn : IsConnected J)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J) (hJ_cont : ContinuousOn (singleMap p ω₂) J) :
    ConnectedSpace (NaturalExt p ω₂ J) := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
  let g : J → J := hJ_maps.restrict (singleMap p ω₂) J J
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hJ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
  let K : ℕ → Set (ℤ → J) := fun N ↦ {ξ : ℤ → J | ∀ i : ℤ, -(N : ℤ) ≤ i → g (ξ i) = ξ (i + 1)}
  have hK_anti : Antitone K := fun M N hMN ξ hξ i hi ↦
    hξ i (le_trans (Int.neg_le_neg (Int.ofNat_le.mpr hMN)) hi)
  have hK_data : ∀ N : ℕ, (K N).Nonempty ∧ IsPreconnected (K N) := fun N ↦ by
    let fN : ({i : ℤ // i ≤ -(N : ℤ)} → J) → ℤ → J := fun u i ↦
      if hi : i ≤ -(N : ℤ) then u ⟨i, hi⟩ else g^[(i + (N : ℤ)).toNat] (u ⟨-(N : ℤ), le_rfl⟩)
    let φ : ({i : ℤ // i ≤ -(N : ℤ)} → J) → K N := fun u ↦ ⟨fN u, fun i hi ↦ by
      by_cases hi1 : i ≤ -(N : ℤ)
      · obtain rfl : i = -(N : ℤ) := by omega
        have h1 : ¬ (-(N : ℤ) + 1 ≤ -(N : ℤ)) := by omega
        have hk : (-(N : ℤ) + 1 + (N : ℤ)).toNat = 1 := by omega
        simp only [fN, le_rfl, ↓reduceDIte, h1, hk, Function.iterate_one]
      · have h2 : ¬ (i + 1 ≤ -(N : ℤ)) := by omega
        have hk : (i + 1 + (N : ℤ)).toNat = (i + (N : ℤ)).toNat + 1 := by omega
        simp only [fN, hi1, ↓reduceDIte, h2, hk, Function.iterate_succ_apply']⟩
    have hcont_φ : Continuous φ := Continuous.subtype_mk (continuous_pi fun i ↦ by
      by_cases hi : i ≤ -(N : ℤ)
      · exact (continuous_apply (⟨i, hi⟩ : {j : ℤ // j ≤ -(N : ℤ)})).congr fun u ↦ by
          dsimp [fN]; split_ifs; rfl
      · exact ((hg_cont.iterate _).comp
          (continuous_apply (⟨-(N : ℤ), le_rfl⟩ : {j : ℤ // j ≤ -(N : ℤ)}))).congr fun u ↦ by
          dsimp [fN]; split_ifs; rfl) _
    have hsurj_φ : Function.Surjective φ := fun ξ ↦ ⟨fun j ↦ ξ.1 j.1, Subtype.ext (funext fun i ↦ by
      change fN (fun j ↦ ξ.1 j.1) i = ξ.1 i; dsimp [fN]; split_ifs with hi
      · rfl
      · have hfwd : ∀ m : ℕ, g^[m] (ξ.1 (-(N : ℤ))) = ξ.1 (-(N : ℤ) + (m : ℤ)) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih,
              ξ.2 (-(N : ℤ) + (m : ℤ)) (le_add_of_nonneg_right (Int.natCast_nonneg m))]
            exact congrArg ξ.1 (by push_cast; ring)
        have hcast : ((i + (N : ℤ)).toNat : ℤ) = i + (N : ℤ) :=
          Int.toNat_of_nonneg (Int.le_of_not_le hi |> fun h ↦ by linarith)
        rw [hfwd, hcast]; exact congrArg ξ.1 (by ring))⟩
    have hConnN : ConnectedSpace (K N) := connectedSpace_iff_univ.mpr
      (Set.image_univ_of_surjective hsurj_φ ▸ isConnected_univ.image φ hcont_φ.continuousOn)
    exact ⟨⟨(φ fun _ ↦ Classical.arbitrary J).1, (φ fun _ ↦ Classical.arbitrary J).2⟩,
      (isConnected_iff_connectedSpace.mpr hConnN).isPreconnected⟩
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦ by
    rw [show K N = ⋂ (i : ℤ) (_ : -(N : ℤ) ≤ i), {ξ : ℤ → J | g (ξ i) = ξ (i + 1)} by
      ext; simp [K]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hg_cont.comp (continuous_apply i)) (continuous_apply (i + 1))
  have hInter_conn : IsConnected (⋂ N : ℕ, K N) :=
    TauCeti.isConnected_iInter_of_directed hK_anti.directed_ge
      (fun N ↦ (hK_data N).1) (fun N ↦ (hK_closed N).isCompact) (fun N ↦ (hK_data N).2)
  have hInter_eq : (⋂ N : ℕ, K N) = {ξ : ℤ → J | ∀ i : ℤ, g (ξ i) = ξ (i + 1)} := by
    ext ξ; simp only [Set.mem_iInter, Set.mem_ofPred_eq, K]
    exact ⟨fun h i ↦ h i.natAbs i (by omega), fun h N i _ ↦ h i⟩
  have : ConnectedSpace {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} :=
    isConnected_iff_connectedSpace.mp (hInter_eq ▸ hInter_conn)
  let eSub : {ξ : ℤ → J // ∀ i : ℤ, g (ξ i) = ξ (i + 1)} ≃ₜ NaturalExt p ω₂ J :=
    { toFun := fun ξ ↦ ⟨fun i ↦ (ξ.1 i).1, fun i ↦ ⟨(ξ.1 i).2, congrArg Subtype.val (ξ.2 i)⟩⟩
      invFun := fun η ↦ ⟨fun i ↦ ⟨η.1 i, (η.2 i).1⟩, fun i ↦ Subtype.ext (η.2 i).2⟩
      left_inv := fun ξ ↦ by ext i; rfl
      right_inv := fun η ↦ by ext i; rfl
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦
        Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _) _ }
  exact connectedSpace_iff_univ.mpr
    (Set.image_univ_of_surjective eSub.surjective ▸
      isConnected_univ.image eSub eSub.continuous.continuousOn)

/-- **Theorem 5 (Chaotic Forcing on a compact invariant interval $J = [a, b]$, `main.tex`,
lines 543–547)**:
if $J = [a, b] \subseteq [1, M_2]$ ($a < b$, $M_2 < 1 + \gamma$, $A(M_2) \le 1$) is forward
invariant, continuous, and topologically transitive under $T$ (hence automatically surjective),
then $U = \mathrm{interior}(x(\hat{J})) \subseteq [1, \infty)$ is nonempty and there exists a
forcing trajectory $\pmb{\lambda}^* \in \hat{J}$ whose forced orbit
$\{f^n_{\pmb{\lambda}^*}(\lambda_{1,0}) : n \in \mathbb{N}\}$ is dense in $U$ for every
initial leverage $\lambda_{1,0} \in [1, \infty)$. -/
theorem chaotic_forcing_dense_orbit_on_Icc (p : ModelParams) {ω₁ ω₂ a b M₂ : ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (ha1 : 1 ≤ a) (hab : a < b) (hbM₂ : b ≤ M₂)
    (hM₂ : M₂ < 1 + p.γ) (hA_le_one : forcingCoeff p M₂ ≤ 1)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) (Set.Icc a b) (Set.Icc a b))
    (hJ_cont : ContinuousOn (singleMap p ω₂) (Set.Icc a b))
    (hJ_trans : Dynamics.IsTopologicallyTransitive
      (hJ_maps.restrict (singleMap p ω₂) (Set.Icc a b) (Set.Icc a b))) :
    let J := Set.Icc a b
    let U := interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))
    U.Nonempty ∧ U ⊆ Set.Ici (1 : ℝ) ∧ ∃ ηStar : NaturalExt p ω₂ J, ∀ {x₀ : ℝ}, 1 ≤ x₀ →
      U ⊆ closure (Set.range (fun n : ℕ ↦ fiberIter p ω₁ ηStar.1 n x₀)) := by
  intro J
  have hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂ := fun _ hy ↦ ⟨le_trans ha1 hy.1, le_trans hy.2 hbM₂⟩
  have hJ_surj : ∀ y ∈ J, ∃ x ∈ J, singleMap p ω₂ x = y :=
    surjective_of_compact_topologicallyTransitive isCompact_Icc hJ_maps hJ_cont hJ_trans
  have hU_ne : (interior (Set.range (fun η : NaturalExt p ω₂ J ↦
      randomFixedPoint p ω₁ η.1))).Nonempty :=
    nonempty_interior_range_randomFixedPoint_of_connected p hω0 hω1 hM₂ hJ_sub hJ_maps hJ_surj
      (connectedSpace_naturalExt_of_isCompact_isConnected p isCompact_Icc (isConnected_Icc hab.le)
        hJ_maps hJ_cont)
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.ne
  refine ⟨hU_ne, chaotic_forcing_dense_orbit_on_open p hω0 hω1 hM₂ isCompact_Icc hJ_sub hJ_maps
    hJ_cont hJ_trans (fun η ↦ ?_) hU_ne⟩
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr hM₂]
  have h1_le : (1 : ℝ) ≤ (forcingCoeff p M₂) ^ (-(1 / 2 : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_nonpos hAmax_pos hA_le_one (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  exact le_trans h1_le
    (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun k ↦ hJ_sub (η.2 k).1)).2.1

private lemma fiberIter_monotoneOn_Ioi (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ) (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (η : NaturalExt p ω₂ J) (k : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    0 < fiberIter p ω₁ η.1 k u ∧ fiberIter p ω₁ η.1 k u ≤ fiberIter p ω₁ η.1 k v := by
  induction k with
  | zero => exact ⟨hu, huv⟩
  | succ k ih =>
    have hy : η.1 (k : ℤ) < 1 + p.γ := lt_of_le_of_lt (hJ_sub (η.2 (k : ℤ)).1).2 hM₂
    refine ⟨fiberMap_pos p hω0 hω1 hy _, ?_⟩
    rcases eq_or_lt_of_le hω0 with rfl | hω0'
    · simp only [fiberIter_succ, fiberMap_def, zero_div, zero_add, le_rfl]
    · exact (fiberMap_strictMonoOn p hω0' hω1 hy).monotoneOn ih.1 (lt_of_lt_of_le ih.1 ih.2) ih.2

private lemma fiberIter_uniform_sync_Ici (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ) (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (η : NaturalExt p ω₂ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N + 1 ≤ n → ∀ {x₀ : ℝ}, 1 ≤ x₀ → dist (fiberIter p ω₁ η.1 n x₀)
      (randomFixedPoint p ω₁ ((naturalExtShift p ω₂ J)^[n] η).1) < ε := by
  set Bmin : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / p.γ ^ 2
  have hBmin_pos : 0 < Bmin := by dsimp [Bmin]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  set xMax : ℝ := Bmin ^ (-(1 / 2 : ℝ))
  have hx_pos : ∀ ζ : NaturalExt p ω₂ J, 0 < randomFixedPoint p ω₁ ζ.1 := fun ζ ↦
    (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun k ↦ hJ_sub (ζ.2 k).1)).1
  rcases Metric.tendsto_atTop.mp (fiber_synchronization_of_pos p hω0 hω1 hM₂ hJ_sub η zero_lt_one
    (hx_pos η)) ε hε with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp (fiber_synchronization_of_pos p hω0 hω1 hM₂ hJ_sub
    (naturalExtShift p ω₂ J η) (Real.rpow_pos_of_pos hBmin_pos _)
    (hx_pos (naturalExtShift p ω₂ J η))) ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn {x₀} hx₀ ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hy0 := hJ_sub (η.2 0).1; have hy0_lt : η.1 0 < 1 + p.γ := lt_of_le_of_lt hy0.2 hM₂
  have hd_hi : 1 + p.γ - η.1 0 ≤ p.γ := by linarith [hy0.1]
  have hd_pos : 0 < 1 + p.γ - η.1 0 := sub_pos.mpr hy0_lt
  have hB0_ge : Bmin ≤ (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 0) ^ 2 := by
    dsimp [Bmin]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  have hstep_le : fiberMap p ω₁ (η.1 0) x₀ ≤ xMax := by
    rw [fiberMap_def]; refine Real.rpow_le_rpow_of_nonpos hBmin_pos ?_ (by norm_num)
    have : 0 ≤ ω₁ / x₀ ^ 2 := div_nonneg hω0 (sq_nonneg x₀); linarith
  have hstep_ge : fiberMap p ω₁ (η.1 0) 1 ≤ fiberMap p ω₁ (η.1 0) x₀ := by
    rcases eq_or_lt_of_le hω0 with rfl | hω0'
    · simp only [fiberMap_def, zero_div, zero_add, le_rfl]
    · exact (fiberMap_strictMonoOn p hω0' hω1 hy0_lt).monotoneOn zero_lt_one
        (lt_of_lt_of_le zero_lt_one hx₀) hx₀
  have hlo : fiberIter p ω₁ η.1 (k + 1) 1 ≤ fiberIter p ω₁ η.1 (k + 1) x₀ := by
    rw [fiberIter_add p ω₁ η.1 k 1 1, fiberIter_add p ω₁ η.1 k 1 x₀]
    exact (fiberIter_monotoneOn_Ioi p hω0 hω1 hM₂ hJ_sub (naturalExtShift p ω₂ J η) k
      (fiberMap_pos p hω0 hω1 hy0_lt 1) hstep_ge).2
  have hhi : fiberIter p ω₁ η.1 (k + 1) x₀ ≤
      fiberIter p ω₁ (naturalExtShift p ω₂ J η).1 k xMax := by
    rw [fiberIter_add p ω₁ η.1 k 1 x₀]
    exact (fiberIter_monotoneOn_Ioi p hω0 hω1 hM₂ hJ_sub (naturalExtShift p ω₂ J η) k
      (fiberMap_pos p hω0 hω1 hy0_lt x₀) hstep_le).2
  have h1 := hN₁ (k + 1) (by omega); have h2 := hN₂ k (by omega)
  rw [Real.dist_eq, sub_zero, abs_abs, fiberIter_randomFixedPoint p hω0 hω1 hM₂ hJ_sub η (k + 1),
    abs_lt] at h1
  rw [Real.dist_eq, sub_zero, abs_abs, fiberIter_randomFixedPoint p hω0 hω1 hM₂ hJ_sub
    (naturalExtShift p ω₂ J η) k, ← Function.iterate_succ_apply (⇑(naturalExtShift p ω₂ J)) k η,
    abs_lt] at h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h1.1, h2.2]

/-- **Theorem 5 (Chaotic Forcing — uniform-time open-set transitions in $U$, `main.tex`,
lines 543–547)**:
under the hypotheses of `chaotic_forcing_dense_orbit_on_open`, for any two nonempty open subsets
$V_1, V_2 \subseteq U$, there exist a forcing trajectory $\pmb{\lambda} \in \hat{J}$ and a
positive time $n > 0$ such that $x(\pmb{\lambda}) \in V_1$ and
$f^n_{\pmb{\lambda}}(\lambda_{1,0}) \in V_2$ simultaneously for all initial leverages
$\lambda_{1,0} \in [1, \infty)$. -/
theorem chaotic_forcing_open_set_meeting (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {J : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) J J) (hJ_cont : ContinuousOn (singleMap p ω₂) J)
    (hJ_trans : Dynamics.IsTopologicallyTransitive (hJ_maps.restrict (singleMap p ω₂) J J))
    (hx_ge_one : ∀ η : NaturalExt p ω₂ J, 1 ≤ randomFixedPoint p ω₁ η.1)
    (hU_ne : (interior (Set.range (fun η : NaturalExt p ω₂ J ↦
      randomFixedPoint p ω₁ η.1))).Nonempty)
    {V₁ V₂ : Set ℝ} (hV₁_open : IsOpen V₁) (hV₁_ne : V₁.Nonempty)
    (hV₁_sub : V₁ ⊆ interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1)))
    (hV₂_open : IsOpen V₂) (hV₂_ne : V₂.Nonempty)
    (hV₂_sub : V₂ ⊆ interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))) :
    ∃ (η : NaturalExt p ω₂ J) (n : ℕ), 0 < n ∧
      randomFixedPoint p ω₁ η.1 ∈ V₁ ∧ ∀ {x₀ : ℝ}, 1 ≤ x₀ → fiberIter p ω₁ η.1 n x₀ ∈ V₂ := by
  let xMap : NaturalExt p ω₂ J → ℝ := fun η ↦ randomFixedPoint p ω₁ η.1
  let TShift := naturalExtShift p ω₂ J
  rcases chaotic_forcing_dense_orbit_on_open p hω0 hω1 hM₂ hJ_comp hJ_sub hJ_maps hJ_cont
    hJ_trans hx_ge_one hU_ne with ⟨_, ηStar, hηStar_dense⟩
  have hU_cl :
      interior (Set.range xMap) ⊆ closure (Set.range (fun r : ℕ ↦ xMap (TShift^[r] ηStar))) :=
    (hηStar_dense (hx_ge_one ηStar)).trans (closure_mono fun _ ⟨r, hr⟩ ↦
      ⟨r, hr ▸ (fiberIter_randomFixedPoint p hω0 hω1 hM₂ hJ_sub ηStar r).symm⟩)
  rcases hV₁_ne with ⟨z₁, hz₁⟩
  rcases mem_closure_iff.mp (hU_cl (hV₁_sub hz₁)) V₁ hV₁_open hz₁ with ⟨_, hmemV₁, m, rfl⟩
  let η : NaturalExt p ω₂ J := TShift^[m] ηStar
  rcases hV₂_ne with ⟨z₂, hz₂⟩
  rcases Metric.isOpen_iff.mp hV₂_open z₂ hz₂ with ⟨δ, hδ, hball_sub⟩
  rcases fiberIter_uniform_sync_Ici p hω0 hω1 hM₂ hJ_sub η (half_pos hδ) with ⟨N, hN⟩
  let W : Set ℝ := V₂ ∩ Metric.ball z₂ (δ / 2)
  have hW_open : IsOpen W := hV₂_open.inter Metric.isOpen_ball
  have hW_inf : W.Infinite := by
    rcases Metric.isOpen_iff.mp hW_open z₂ ⟨hz₂, Metric.mem_ball_self (half_pos hδ)⟩ with
      ⟨ρ, _, hball⟩
    exact (Set.Ioo_infinite (by linarith : z₂ - ρ < z₂ + ρ)).mono fun w hw ↦ hball
      (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]))
  let S : Set ℝ := (fun r ↦ xMap (TShift^[r] ηStar)) '' Set.Iic (m + N)
  have hS_fin : S.Finite := (Set.finite_le_nat (m + N)).image _
  rcases (hW_inf.sdiff hS_fin).nonempty with ⟨w, hwW, hwS⟩
  rcases mem_closure_iff.mp (hU_cl (hV₂_sub hwW.1)) (W \ S) (hW_open.sdiff hS_fin.isClosed)
    ⟨hwW, hwS⟩ with ⟨_, ⟨hrW, hrnS⟩, r, rfl⟩
  have hr_gt : m + N < r := not_le.mp fun hle ↦ hrnS ⟨r, hle, rfl⟩
  set n : ℕ := r - m
  refine ⟨η, n, by omega, hmemV₁, fun {x₀} hx₀ ↦ hball_sub (Metric.mem_ball.mpr ?_)⟩
  have hshift_eq : TShift^[n] η = TShift^[r] ηStar := by
    change TShift^[n] (TShift^[m] ηStar) = TShift^[r] ηStar
    rw [← Function.iterate_add_apply (⇑TShift) n m ηStar, show n + m = r by omega]
  calc
    dist (fiberIter p ω₁ η.1 n x₀) z₂
        ≤ dist (fiberIter p ω₁ η.1 n x₀) (xMap (TShift^[n] η)) + dist (xMap (TShift^[n] η)) z₂ :=
          dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN n (by omega) hx₀) (by rw [hshift_eq]; exact hrW.2)
    _ = δ := add_halves δ

private lemma isConnected_naturalExt_slice_of_Icc_perm (p : ModelParams) {ω₂ : ℝ} {m : ℕ}
    (a b : Fin m → ℝ) (hab : ∀ k, a k < b k)
    (hJ_cont : ContinuousOn (singleMap p ω₂) (⋃ k : Fin m, Set.Icc (a k) (b k)))
    (σe : Equiv.Perm (Fin m))
    (hσ_maps : ∀ k, Set.MapsTo (singleMap p ω₂) (Set.Icc (a k) (b k))
      (Set.Icc (a (σe k)) (b (σe k))))
    (hσ_surj : ∀ k, ∀ y ∈ Set.Icc (a (σe k)) (b (σe k)),
      ∃ x ∈ Set.Icc (a k) (b k), singleMap p ω₂ x = y)
    (k₀ : Fin m) :
    let J := ⋃ k : Fin m, Set.Icc (a k) (b k)
    ∃ S : Set (NaturalExt p ω₂ J), IsConnected S ∧
      (∃ η₁ ∈ S, η₁.1 (-1) = a k₀) ∧ (∃ η₂ ∈ S, η₂.1 (-1) = b k₀) := by
  intro J
  let T := singleMap p ω₂
  let I : Fin m → Set ℝ := fun k ↦ Set.Icc (a k) (b k)
  have hI_sub_J : ∀ k, I k ⊆ J := fun k ↦ Set.subset_iUnion I k
  let idx : ℤ → Fin m := fun i ↦ (σe ^ (i + 1)) k₀
  have hidx_neg1 : idx (-1) = k₀ := by simp [idx]
  have hidx_succ : ∀ i : ℤ, σe (idx i) = idx (i + 1) := fun i ↦ by
    change σe ((σe ^ (i + 1)) k₀) = (σe ^ (i + 1 + 1)) k₀
    conv_rhs => rw [show i + 1 + 1 = 1 + (i + 1) by ring, zpow_add, zpow_one]
    rfl
  have hfwd_mem : ∀ (i : ℤ) (n : ℕ) (x : ℝ), x ∈ I (idx i) → T^[n] x ∈ I (idx (i + n)) := by
    intro i n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hstep := hσ_maps (idx (i + n)) (ih x hx)
      rw [hidx_succ (i + n), show i + (n : ℤ) + 1 = i + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
        at hstep
      exact hstep
  have hfwd_cont : ∀ (i : ℤ) (n : ℕ), Continuous (fun x : I (idx i) ↦ T^[n] x.1) := by
    intro i n
    induction n with
    | zero => simpa using continuous_subtype_val
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', Function.comp_def] using
        hJ_cont.comp_continuous ih fun x ↦ hI_sub_J _ (hfwd_mem i n x.1 x.2)
  have : ∀ i : ℤ, CompactSpace (I (idx i)) := fun i ↦
    isCompact_iff_compactSpace.mp isCompact_Icc
  have : ∀ i : ℤ, ConnectedSpace (I (idx i)) := fun i ↦
    isConnected_iff_connectedSpace.mp (isConnected_Icc (hab (idx i)).le)
  let P := ∀ i : ℤ, I (idx i)
  let K : ℕ → Set P := fun N ↦ {ξ : P | ∀ i : ℤ, -(N : ℤ) ≤ i → T (ξ i).1 = (ξ (i + 1)).1}
  have hK_anti : Antitone K := fun M N hMN ξ hξ i hi ↦
    hξ i (le_trans (Int.neg_le_neg (Int.ofNat_le.mpr hMN)) hi)
  have hK_data : ∀ N : ℕ, (K N).Nonempty ∧ IsPreconnected (K N) := fun N ↦ by
    let QN := ∀ j : {i : ℤ // i ≤ -(N : ℤ)}, I (idx j.1)
    let fN : QN → P := fun u i ↦
      if hi : i ≤ -(N : ℤ) then u ⟨i, hi⟩
      else ⟨T^[(i + (N : ℤ)).toNat] (u ⟨-(N : ℤ), le_rfl⟩).1, by
        have hcast : -(N : ℤ) + ((i + (N : ℤ)).toNat : ℤ) = i := by omega
        simpa only [hcast] using
          hfwd_mem (-(N : ℤ)) (i + (N : ℤ)).toNat (u ⟨-(N : ℤ), le_rfl⟩).1
            (u ⟨-(N : ℤ), le_rfl⟩).2⟩
    let φ : QN → K N := fun u ↦ ⟨fN u, fun i hi ↦ by
      by_cases hi1 : i ≤ -(N : ℤ)
      · obtain rfl : i = -(N : ℤ) := by omega
        have h1 : ¬ (-(N : ℤ) + 1 ≤ -(N : ℤ)) := by omega
        have hk : (-(N : ℤ) + 1 + (N : ℤ)).toNat = 1 := by omega
        simp only [fN, le_rfl, ↓reduceDIte, h1, hk, Function.iterate_one]
      · have h2 : ¬ (i + 1 ≤ -(N : ℤ)) := by omega
        have hk : (i + 1 + (N : ℤ)).toNat = (i + (N : ℤ)).toNat + 1 := by omega
        simp only [fN, hi1, ↓reduceDIte, h2, hk, Function.iterate_succ_apply']⟩
    have hcont_φ : Continuous φ := Continuous.subtype_mk (continuous_pi fun i ↦ by
      by_cases hi : i ≤ -(N : ℤ)
      · exact (continuous_apply (⟨i, hi⟩ : {j : ℤ // j ≤ -(N : ℤ)})).congr fun u ↦ by
          simp only [fN, hi, ↓reduceDIte]
      · exact (Continuous.subtype_mk ((hfwd_cont (-(N : ℤ)) (i + (N : ℤ)).toNat).comp
          (continuous_apply (⟨-(N : ℤ), le_rfl⟩ : {j : ℤ // j ≤ -(N : ℤ)}))) fun u ↦ by
            have hcast : -(N : ℤ) + ((i + (N : ℤ)).toNat : ℤ) = i := by omega
            simpa only [hcast, Function.comp_apply] using
              hfwd_mem (-(N : ℤ)) (i + (N : ℤ)).toNat (u ⟨-(N : ℤ), le_rfl⟩).1
                (u ⟨-(N : ℤ), le_rfl⟩).2).congr fun u ↦ by
          simp only [fN, hi, ↓reduceDIte, Function.comp_apply]) _
    have hsurj_φ : Function.Surjective φ := fun ξ ↦
      ⟨fun j ↦ ξ.1 j.1, Subtype.ext (funext fun i ↦ Subtype.ext (by
        change (fN (fun j ↦ ξ.1 j.1) i).1 = (ξ.1 i).1
        dsimp [fN]; split_ifs with hi
        · rfl
        · have hfwd : ∀ k : ℕ, T^[k] (ξ.1 (-(N : ℤ))).1 = (ξ.1 (-(N : ℤ) + (k : ℤ))).1 := by
            intro k
            induction k with
            | zero =>
              simp only [Function.iterate_zero, id_eq]
              exact congrArg (fun j ↦ (ξ.1 j).1) (by omega)
            | succ k ih =>
              rw [Function.iterate_succ_apply', ih,
                ξ.2 (-(N : ℤ) + (k : ℤ)) (le_add_of_nonneg_right (Int.natCast_nonneg k))]
              exact congrArg (fun j ↦ (ξ.1 j).1) (by push_cast; ring)
          have hcast : ((i + (N : ℤ)).toNat : ℤ) = i + (N : ℤ) := by omega
          dsimp only
          rw [hfwd, hcast]
          exact congrArg (fun j ↦ (ξ.1 j).1) (by ring)))⟩
    have hConnN : ConnectedSpace (K N) := connectedSpace_iff_univ.mpr
      (Set.image_univ_of_surjective hsurj_φ ▸ isConnected_univ.image φ hcont_φ.continuousOn)
    exact ⟨⟨(φ (fun _ ↦ Classical.arbitrary _)).1, (φ (fun _ ↦ Classical.arbitrary _)).2⟩,
      (isConnected_iff_connectedSpace.mpr hConnN).isPreconnected⟩
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦ by
    rw [show K N = ⋂ (i : ℤ) (_ : -(N : ℤ) ≤ i), {ξ : P | T (ξ i).1 = (ξ (i + 1)).1} by
      ext; simp [K]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq
        (hJ_cont.comp_continuous (continuous_subtype_val.comp (continuous_apply i))
          fun ξ ↦ hI_sub_J _ (ξ i).2)
        (continuous_subtype_val.comp (continuous_apply (i + 1)))
  let SP : Set P := ⋂ N : ℕ, K N
  have hSP_conn : IsConnected SP :=
    TauCeti.isConnected_iInter_of_directed hK_anti.directed_ge
      (fun N ↦ (hK_data N).1) (fun N ↦ (hK_closed N).isCompact) (fun N ↦ (hK_data N).2)
  have hSP_mem : ∀ ξ : P, ξ ∈ SP ↔ ∀ i : ℤ, T (ξ i).1 = (ξ (i + 1)).1 := fun ξ ↦ by
    simp only [SP, Set.mem_iInter, Set.mem_ofPred_eq, K]
    exact ⟨fun h i ↦ h i.natAbs i (by omega), fun h N i _ ↦ h i⟩
  have : ConnectedSpace SP := isConnected_iff_connectedSpace.mp hSP_conn
  let emb : SP → NaturalExt p ω₂ J := fun ξ ↦
    ⟨fun i ↦ (ξ.1 i).1, fun i ↦ ⟨hI_sub_J _ (ξ.1 i).2, (hSP_mem ξ.1).mp ξ.2 i⟩⟩
  have hcont_emb : Continuous emb := Continuous.subtype_mk (continuous_pi fun i ↦
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)) _
  have hS_conn : IsConnected (Set.range emb) := isConnected_range hcont_emb
  choose pre hpre_mem hpre_eq using fun (i : ℤ) (z : I (idx (i + 1))) ↦
    hσ_surj (idx i) z.1 (by rw [hidx_succ i]; exact z.2)
  have hex_at_neg1 : ∀ y ∈ I k₀, ∃ η ∈ Set.range emb, η.1 (-1) = y := fun y hy ↦ by
    have hy_neg1 : y ∈ I (idx (-1)) := hidx_neg1.symm ▸ hy
    let back : ∀ n : ℕ, I (idx (Int.negSucc n)) := fun n ↦
      Nat.rec ⟨y, hy_neg1⟩ (fun k prev ↦
        have hstep : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        ⟨pre (Int.negSucc (k + 1)) ⟨prev.1, hstep.symm ▸ prev.2⟩,
          hpre_mem (Int.negSucc (k + 1)) ⟨prev.1, hstep.symm ▸ prev.2⟩⟩) n
    let seq : P := fun i ↦
      match i with
      | Int.ofNat n => ⟨T^[n + 1] y, by
          have hcast : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = Int.ofNat n := by
            rw [Int.ofNat_eq_natCast]; omega
          simpa only [hcast] using hfwd_mem (-1) (n + 1) y hy_neg1⟩
      | Int.negSucc n => back n
    have hseq_coh : ∀ i : ℤ, T (seq i).1 = (seq (i + 1)).1 := fun i ↦ by
      cases i with
      | ofNat n =>
        change T (T^[n + 1] y) = T^[n + 2] y
        rw [← Function.iterate_succ_apply' T (n + 1)]
      | negSucc n =>
        cases n with
        | zero =>
          change T y = T^[1] y
          rw [Function.iterate_one]
        | succ k =>
          have hstep : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
          rw [hstep]
          exact hpre_eq (Int.negSucc (k + 1)) ⟨(back k).1, hstep.symm ▸ (back k).2⟩
    refine ⟨emb ⟨seq, (hSP_mem seq).mpr hseq_coh⟩, ⟨⟨seq, (hSP_mem seq).mpr hseq_coh⟩, rfl⟩, rfl⟩
  exact ⟨Set.range emb, hS_conn,
    hex_at_neg1 (a k₀) (Set.left_mem_Icc.mpr (hab k₀).le),
    hex_at_neg1 (b k₀) (Set.right_mem_Icc.mpr (hab k₀).le)⟩

/-- **Theorem 5 (Chaotic Forcing on a finite union of compact intervals
$J = \bigcup_{k=1}^m [a_k, b_k]$, `main.tex`, lines 543–547)**:
if $J = \bigcup_{k=1}^m [a_k, b_k] \subseteq [1, M_2]$ is a nonempty finite union of pairwise
disjoint non-degenerate compact intervals ($a_k < b_k$, $M_2 < 1 + \gamma$, $A(M_2) \le 1$)
that is forward invariant, continuous, and topologically transitive under $T$ (hence
automatically surjective), then $U = \mathrm{interior}(x(\hat{J})) \subseteq [1, \infty)$ is
nonempty and there exists a forcing trajectory $\pmb{\lambda}^* \in \hat{J}$ whose forced orbit
$\{f^n_{\pmb{\lambda}^*}(\lambda_{1,0}) : n \in \mathbb{N}\}$ is dense in $U$ for every
initial leverage $\lambda_{1,0} \in [1, \infty)$. -/
theorem chaotic_forcing_dense_orbit_on_finUnion_Icc (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {m : ℕ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hm : 0 < m) (a b : Fin m → ℝ)
    (ha1 : ∀ k, 1 ≤ a k) (hab : ∀ k, a k < b k) (hbM₂ : ∀ k, b k ≤ M₂)
    (hdisj : Pairwise fun j k ↦ Disjoint (Set.Icc (a j) (b j)) (Set.Icc (a k) (b k)))
    (hM₂ : M₂ < 1 + p.γ) (hA_le_one : forcingCoeff p M₂ ≤ 1)
    (hJ_maps : Set.MapsTo (singleMap p ω₂) (⋃ k : Fin m, Set.Icc (a k) (b k))
      (⋃ k : Fin m, Set.Icc (a k) (b k)))
    (hJ_cont : ContinuousOn (singleMap p ω₂) (⋃ k : Fin m, Set.Icc (a k) (b k)))
    (hJ_trans : Dynamics.IsTopologicallyTransitive
      (hJ_maps.restrict (singleMap p ω₂) (⋃ k : Fin m, Set.Icc (a k) (b k))
        (⋃ k : Fin m, Set.Icc (a k) (b k)))) :
    let J := ⋃ k : Fin m, Set.Icc (a k) (b k)
    let U := interior (Set.range (fun η : NaturalExt p ω₂ J ↦ randomFixedPoint p ω₁ η.1))
    U.Nonempty ∧ U ⊆ Set.Ici (1 : ℝ) ∧ ∃ ηStar : NaturalExt p ω₂ J, ∀ {x₀ : ℝ}, 1 ≤ x₀ →
      U ⊆ closure (Set.range (fun n : ℕ ↦ fiberIter p ω₁ ηStar.1 n x₀)) := by
  intro J
  let T := singleMap p ω₂
  let I : Fin m → Set ℝ := fun k ↦ Set.Icc (a k) (b k)
  have hI_sub_J : ∀ k, I k ⊆ J := fun k ↦ Set.subset_iUnion I k
  have hJ_comp : IsCompact J := isCompact_iUnion fun _ ↦ isCompact_Icc
  have hJ_sub : J ⊆ Set.Icc (1 : ℝ) M₂ :=
    Set.iUnion_subset fun k _ hx ↦ ⟨le_trans (ha1 k) hx.1, le_trans hx.2 (hbM₂ k)⟩
  have hJ_surj : ∀ y ∈ J, ∃ x ∈ J, T x = y :=
    surjective_of_compact_topologicallyTransitive hJ_comp hJ_maps hJ_cont hJ_trans
  have ha_mem : ∀ k, a k ∈ I k := fun k ↦ Set.left_mem_Icc.mpr (hab k).le
  choose σ hσ_a using fun k ↦ Set.mem_iUnion.mp (hJ_maps (hI_sub_J k (ha_mem k)))
  have hσ_maps : ∀ k, Set.MapsTo T (I k) (I (σ k)) := fun k ↦ by
    have hpreconn : IsPreconnected (T '' I k) :=
      (isConnected_Icc (hab k).le).isPreconnected.image T (hJ_cont.mono (hI_sub_J k))
    let U₁ : Set ℝ := I (σ k)
    let U₂ : Set ℝ := ⋃ (j : Fin m) (_ : j ≠ σ k), I j
    have hU₂_closed : IsClosed U₂ :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
    have hdisj_U : Disjoint U₁ U₂ :=
      Set.disjoint_iUnion_right.mpr fun j ↦
        Set.disjoint_iUnion_right.mpr fun hj ↦ hdisj hj.symm
    have hsub_union : T '' I k ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion.mp (hJ_maps (hI_sub_J k hx)) with ⟨j, hj⟩
      by_cases hjeq : j = σ k
      · exact Or.inl (show T x ∈ I (σ k) from hjeq ▸ hj)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjeq, hj⟩⟩)
    have hdisj_inter : (T '' I k ∩ (U₁ ∩ U₂)) = ∅ := by
      rw [hdisj_U.inter_eq, Set.inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hpreconn) U₁ U₂
      isClosed_Icc hU₂_closed hsub_union hdisj_inter with hleft | hright
    · exact fun x hx ↦ hleft ⟨x, hx, rfl⟩
    · exfalso
      exact Set.disjoint_left.mp hdisj_U (hσ_a k) (hright ⟨a k, ha_mem k, rfl⟩)
  have hσ_surj : Function.Surjective σ := fun j ↦ by
    rcases hJ_surj (a j) (hI_sub_J j (ha_mem j)) with ⟨x, hxJ, hxT⟩
    rcases Set.mem_iUnion.mp hxJ with ⟨k, hxk⟩
    refine ⟨k, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxT ▸ hσ_maps k hxk) (ha_mem j)
  have hσ_bij : Function.Bijective σ := ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
  let σe : Equiv.Perm (Fin m) := Equiv.ofBijective σ hσ_bij
  have hσ_surj_fiber : ∀ k, ∀ y ∈ I (σe k), ∃ x ∈ I k, T x = y := fun k y hy ↦ by
    rcases hJ_surj y (hI_sub_J (σe k) hy) with ⟨x, hxJ, hxT⟩
    rcases Set.mem_iUnion.mp hxJ with ⟨j, hxj⟩
    have hjeq : j = k := σe.injective (by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hxT ▸ hσ_maps j hxj) hy)
    exact ⟨x, hjeq ▸ hxj, hxT⟩
  let k₀ : Fin m := ⟨0, hm⟩
  rcases isConnected_naturalExt_slice_of_Icc_perm p a b hab hJ_cont σe hσ_maps hσ_surj_fiber k₀
    with ⟨S, hS_conn, ⟨η₁, hη₁S, hη₁_val⟩, ⟨η₂, hη₂S, hη₂_val⟩⟩
  have hU_ne : (interior (Set.range (fun η : NaturalExt p ω₂ J ↦
      randomFixedPoint p ω₁ η.1))).Nonempty :=
    nonempty_interior_range_randomFixedPoint_of_isConnected_subset p hω0 hω1 hM₂ hJ_sub
      hS_conn hη₁S hη₂S (by rw [hη₁_val, hη₂_val]; exact (hab k₀).ne)
  exact ⟨hU_ne, chaotic_forcing_dense_orbit_on_open p hω0 hω1 hM₂ hJ_comp hJ_sub hJ_maps
    hJ_cont hJ_trans
    (fun η ↦ one_le_randomFixedPoint_of_forcingCoeff_le_one p hω0 hω1 hM₂ hA_le_one
      fun k ↦ hJ_sub (η.2 k).1)
    hU_ne⟩

end

end Papers.arxiv_2601_01505
