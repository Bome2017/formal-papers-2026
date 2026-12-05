module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tauheed, Akhlad Iqbal, Amir Suhail,
   "Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex
   Functions", arXiv:2602.23704, https://arxiv.org/abs/2602.23704. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23704.Preinvexity
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Pseudo Preinvexity, LU-Epigraphs, Composition Closure, and Sublevel Sets

Formalization of pseudo strongly LU-$\mathcal{E}$-preinvexity (counterexample, sharp repair, and
Example 3.3), pointwise LU-supremum closure, $G$-strongly $\mathcal{E}$-invex epigraph
characterization, LU-monotone composition closure, and sublevel-set invexity from Sections 3.4–3.8
of `arXiv:2602.23704`, verified in Lean under standard Lean axioms.

## Main declarations

- **Pseudo strongly LU-$\mathcal{E}$-preinvexity and Example 3.3 (`Papers.arxiv_2602_23704`)**:
  - `theorem3_4_counterexample`, `isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints`
  - `example3_3_isSLUEPreinvexOn_and_isPSLUEPreinvexOn`
- **Pointwise LU-supremum closure**:
  - `isSLUEPreinvexOn_of_isLUSup`
- **$G$-strongly $\mathcal{E}$-invex sets and epigraph characterization**:
  - `IsGSEInvexSet`, `isGSEInvexSet_def`, `isGSEInvexSet_iff`
  - `luEpigraph`, `luEpigraph_def`, `mem_luEpigraph_iff`
  - `isStronglyEInvexSet_iff_prod_isGSEInvexSet`
  - `theorem3_6_converse`, `theorem3_6_forward_counterexample`,
    `isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph`
- **Composition closure and sublevel-set invexity**:
  - `ex3_4_smul_isLUMonotone`, `comp_isLUMonotone_isPosHomogeneous_counterexample`
  - `IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous`, `IsSLUEPreinvexOn.smulReal_of_nonneg`
  - `isStronglyEInvexSet_sublevel`, `isStronglyEInvexSet_sublevel_fin`

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704`, lines 733–993):

- `\label{theorem 3.4 p4}`: `theorem3_4_counterexample`,
  `isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints`.
- `\label{example3.3}`: `example3_3_isSLUEPreinvexOn_and_isPSLUEPreinvexOn`.
- Unnumbered supremum closure theorem: `isSLUEPreinvexOn_of_isLUSup`.
- $G$-strongly $\mathcal{E}$-invex sets, epigraph, and `\label{theorem 3.6 p4}`: `IsGSEInvexSet`,
  `luEpigraph`, `isStronglyEInvexSet_iff_prod_isGSEInvexSet`, `theorem3_6_converse`,
  `theorem3_6_forward_counterexample`, `isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph`.
- LU-monotonicity, positive scalar multiplication example, and unnumbered composition theorem:
  `ex3_4_smul_isLUMonotone`, `comp_isLUMonotone_isPosHomogeneous_counterexample`,
  `IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous`, `IsSLUEPreinvexOn.smulReal_of_nonneg`.
- `\label{theorem 3.8}`: `isStronglyEInvexSet_sublevel`, `isStronglyEInvexSet_sublevel_fin`.

## Formalization Notes

- `\label{theorem 3.4 p4}`: strong LU-$\mathcal{E}$-preinvexity does not imply pseudo strongly
  LU-$\mathcal{E}$-preinvexity under the partial LU strict order $\prec$, because one endpoint
  may be equal while $\lambda(\lambda - 1) < 0$ swaps endpoints in interval scalar multiplication
  (`theorem3_4_counterexample`). Under strict ordering of both endpoints whenever
  $\tilde{h}(\mathcal{E}(\zeta)) \prec \tilde{h}(\mathcal{E}(\delta))$, the implication holds
  (`isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints`).
- `\label{theorem 3.6 p4}`: surjectivity of $\mathcal{E}_0$ and translation invariance on
  $\tilde{h}(\zeta) + [t, t]$ ($t \ge 0$) do not imply LU-monotonicity of $\mathcal{E}_0$ on
  non-degenerate intervals above $\tilde{h}(\zeta)$, so the forward direction fails
  (`theorem3_6_forward_counterexample`). Adding `NonemptyInterval.IsLUMonotone E₀` yields an
  exact equivalence (`isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph`).
- Composition theorem (`main.tex` L944–966): LU-monotonicity and positive homogeneity of
  $\varphi : \mathcal{I}(\mathbb{R}) \to \mathcal{I}(\mathbb{R})$ do not imply LU-subadditivity,
  so $\varphi \circ \tilde{h}$ need not be strongly LU-$\mathcal{E}$-preinvex
  (`comp_isLUMonotone_isPosHomogeneous_counterexample`). Adding LU-subadditivity yields the
  sharp closure result (`IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous`).
-/

public section

namespace Papers.arxiv_2602_23704

open scoped NonemptyInterval IntervalDominance

/-! ### Pseudo strongly LU-$\mathcal{E}$-preinvexity: counterexample, repair, and Example 3.3 -/

section PseudoPreinvex

private lemma domLe_convexCombo_iff {u v w : NonemptyInterval ℝ} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    u.domLe (v.smulReal lam + w.smulReal (1 - lam)) ↔
      u.fst ≤ lam * v.fst + (1 - lam) * w.fst ∧ u.snd ≤ lam * v.snd + (1 - lam) * w.snd := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  rw [NonemptyInterval.domLe_iff, NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    NonemptyInterval.fst_smulReal_of_nonneg hlam.1, NonemptyInterval.snd_smulReal_of_nonneg hlam.1,
    NonemptyInterval.fst_smulReal_of_nonneg h1, NonemptyInterval.snd_smulReal_of_nonneg h1]

private lemma isStronglyEInvexSet_Iic_zero :
    IsStronglyEInvexSet (id : ℝ → ℝ) (fun u v ↦ u - v) (Set.Iic (0 : ℝ)) := by
  rw [isStronglyEInvexSet_iff]
  intro ζ hζ δ hδ α hα lam hlam
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hζ' : ζ ≤ 0 := hζ
  have hδ' : δ ≤ 0 := hδ
  have hcomb : lam * ζ + (1 - lam) * δ ≤ 0 := by nlinarith [hlam.1]
  have hp : α • δ + id δ + lam • ((α • ζ + id ζ) - (α • δ + id δ)) =
      (1 + α) * (lam * ζ + (1 - lam) * δ) := by
    change α * δ + δ + lam * ((α * ζ + ζ) - (α * δ + δ)) = _; ring
  change α • δ + id δ + lam • ((α • ζ + id ζ) - (α • δ + id δ)) ≤ 0
  rw [hp]; nlinarith [hα.1]

private lemma snd_pos_of_zero_domLt {u : NonemptyInterval ℝ}
    (hu : (0 : NonemptyInterval ℝ).domLt u) : 0 < u.snd := by
  rw [NonemptyInterval.domLt_iff_domLe_and_ne, NonemptyInterval.domLe_iff] at hu
  rcases hu with ⟨⟨hf, hs⟩, hne⟩
  simp only [NonemptyInterval.fst_zero, NonemptyInterval.snd_zero] at hf hs
  by_contra hnot
  have hs0 : u.snd = 0 := le_antisymm (not_lt.mp hnot) hs
  have hf0 : u.fst = 0 := le_antisymm (u.fst_le_snd.trans hs0.le) hf
  exact hne (NonemptyInterval.ext (Prod.ext (by simp [hf0]) (by simp [hs0])))

/-- Counterexample refuting the unconditional implication from strong LU-`E`-preinvexity to
pseudo strong LU-`E`-preinvexity: on `S = (-∞, 0]` with `E = id`, `Ψ u v = u - v`, and
`h x = [0, max 0 (x + 1)]`, `h` is strongly LU-`E`-preinvex on `S`, yet not pseudo strongly
LU-`E`-preinvex (tested at `ζ = -1`, `δ = 0`, `α = 0`, `λ = 1/2`, where `h (-1) ≺ h 0` with
equal lower endpoints while `(Φ (-1) 0).smulReal (-1/4)` has strictly negative lower endpoint). -/
theorem theorem3_4_counterexample :
    let S : Set ℝ := Set.Iic 0
    let E : ℝ → ℝ := id
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let h : ℝ → NonemptyInterval ℝ := fun x ↦
      ⟨(0, max 0 (x + 1)), le_max_left 0 (x + 1)⟩
    IsSLUEPreinvexOn E Ψ S h ∧ ¬ IsPSLUEPreinvexOn E Ψ S h := by
  intro S E Ψ h
  refine ⟨isSLUEPreinvexOn_iff.mpr
    ⟨isStronglyEInvexSet_Iic_zero, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩, ?_⟩
  · have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hζ' : ζ ≤ 0 := hζ
    have hδ' : δ ≤ 0 := hδ
    have hcomb : lam * ζ + (1 - lam) * δ ≤ 0 := by nlinarith [hlam.1]
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        (1 + α) * (lam * ζ + (1 - lam) * δ) := by
      change α * δ + δ + lam * ((α * ζ + ζ) - (α * δ + δ)) = _; ring
    rw [hp, domLe_convexCombo_iff hlam]; dsimp [h, E]; simp only [mul_zero, add_zero]
    refine ⟨le_rfl, max_le ?_ ?_⟩
    · have hmax1 : 0 ≤ max 0 (ζ + 1) := le_max_left _ _
      have hmax2 : 0 ≤ max 0 (δ + 1) := le_max_left _ _
      nlinarith [hlam.1]
    · have hmax1 : ζ + 1 ≤ max 0 (ζ + 1) := le_max_right _ _
      have hmax2 : δ + 1 ≤ max 0 (δ + 1) := le_max_right _ _
      nlinarith [hα.1, hlam.1]
  · intro hps
    rcases isPSLUEPreinvexOn_iff.mp hps with ⟨_, Φ, hΦpos, hΦ⟩
    have hlt : (h (E (-1))).domLt (h (E 0)) := by
      rw [NonemptyInterval.domLt_iff_domLe_and_ne, NonemptyInterval.domLe_iff]
      refine ⟨by dsimp [h, E]; norm_num, fun heq ↦ ?_⟩
      have hsnd := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) heq
      dsimp [h, E] at hsnd; norm_num at hsnd
    have hle := hΦ (ζ := (-1 : ℝ)) (by norm_num : (-1 : ℝ) ≤ 0)
      (δ := (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 0)
      (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
      (lam := (1 / 2 : ℝ)) (by constructor <;> norm_num) hlt
    rw [NonemptyInterval.domLe_iff] at hle
    have hfst := hle.1
    have hneg : (1 / 2 : ℝ) * (1 / 2 - 1) ≤ 0 := by norm_num
    have hpos : 0 < (Φ (E (-1)) (E 0)).snd := snd_pos_of_zero_domLt (hΦpos _ _)
    simp only [NonemptyInterval.fst_add, NonemptyInterval.fst_smulReal_of_nonpos hneg] at hfst
    dsimp [h] at hfst; nlinarith

/-- Sharp repair of the implication from strong LU-`E`-preinvexity to pseudo strong
LU-`E`-preinvexity: if `h` is strongly LU-`E`-preinvex on `S` and whenever
`(h (E ζ)).domLt (h (E δ))` both endpoints are strictly ordered, then `h` is pseudo strongly
LU-`E`-preinvex on `S`. -/
theorem isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints
    {V : Type*} [AddCommGroup V] [Module ℝ V] {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h)
    (hstrict : ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → (h (E ζ)).domLt (h (E δ)) →
      (h (E ζ)).fst < (h (E δ)).fst ∧ (h (E ζ)).snd < (h (E δ)).snd) :
    IsPSLUEPreinvexOn E Ψ S h := by
  classical
  let Φ : V → V → NonemptyInterval ℝ := fun u v ↦
    NonemptyInterval.pure
      (if (h u).fst < (h v).fst ∧ (h u).snd < (h v).snd then
        min ((h v).fst - (h u).fst) ((h v).snd - (h u).snd)
      else 1)
  refine isPSLUEPreinvexOn_iff.mpr
    ⟨hh.isStronglyEInvexSet, Φ, fun u v ↦ ?_, fun ζ hζ δ hδ α hα lam hlam hlt ↦ ?_⟩
  · dsimp [Φ]
    rw [show (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 from rfl,
      NonemptyInterval.pure_domLt_pure]
    split_ifs with hc
    · exact lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
    · norm_num
  · have hboth := hstrict hζ hδ hlt
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hΦeq : Φ (E ζ) (E δ) =
        NonemptyInterval.pure
          (min ((h (E δ)).fst - (h (E ζ)).fst) ((h (E δ)).snd - (h (E ζ)).snd)) := by
      dsimp [Φ]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hboth hnot]
    refine NonemptyInterval.domLe_trans (hh.apply_le hζ hδ hα hlam) ?_
    rw [hΦeq, NonemptyInterval.smulReal_pure, NonemptyInterval.domLe_iff]
    simp only [NonemptyInterval.fst_add, NonemptyInterval.snd_add,
      NonemptyInterval.fst_smulReal_of_nonneg hlam.1,
      NonemptyInterval.snd_smulReal_of_nonneg hlam.1,
      NonemptyInterval.fst_smulReal_of_nonneg h1,
      NonemptyInterval.snd_smulReal_of_nonneg h1,
      NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
    set m := min ((h (E δ)).fst - (h (E ζ)).fst) ((h (E δ)).snd - (h (E ζ)).snd)
    have hm_pos : 0 ≤ m := le_min (sub_nonneg.mpr hboth.1.le) (sub_nonneg.mpr hboth.2.le)
    have hm1 : m ≤ (h (E δ)).fst - (h (E ζ)).fst := min_le_left _ _
    have hm2 : m ≤ (h (E δ)).snd - (h (E ζ)).snd := min_le_right _ _
    have h1m : (1 - lam) * m ≤ m := by nlinarith [hlam.1, hm_pos]
    have hkey1 : lam * ((1 - lam) * m) ≤ lam * ((h (E δ)).fst - (h (E ζ)).fst) :=
      mul_le_mul_of_nonneg_left (h1m.trans hm1) hlam.1
    have hkey2 : lam * ((1 - lam) * m) ≤ lam * ((h (E δ)).snd - (h (E ζ)).snd) :=
      mul_le_mul_of_nonneg_left (h1m.trans hm2) hlam.1
    constructor <;> linarith

/-- On `(-∞, 0]`, `h ζ = [ζ, ζ + 1/2]` with `E ζ = ⌊ζ⌋` and `Ψ u v = u - v` is both strongly
LU-`E`-preinvex and pseudo strongly LU-`E`-preinvex. -/
theorem example3_3_isSLUEPreinvexOn_and_isPSLUEPreinvexOn :
    let S : Set ℝ := Set.Iic 0
    let E : ℝ → ℝ := fun ζ ↦ (Int.floor ζ : ℝ)
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let h : ℝ → NonemptyInterval ℝ := fun ζ ↦ ⟨(ζ, ζ + 1 / 2), by linarith⟩
    IsSLUEPreinvexOn E Ψ S h ∧ IsPSLUEPreinvexOn E Ψ S h := by
  intro S E Ψ h
  have hS : IsStronglyEInvexSet E Ψ S := by
    rw [isStronglyEInvexSet_iff]
    intro ζ hζ δ hδ α hα lam hlam
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hζ' : ζ ≤ 0 := hζ
    have hδ' : δ ≤ 0 := hδ
    have hfζ : (Int.floor ζ : ℝ) ≤ 0 := (Int.floor_le ζ).trans hζ'
    have hfδ : (Int.floor δ : ℝ) ≤ 0 := (Int.floor_le δ).trans hδ'
    have hcomb : lam * ζ + (1 - lam) * δ ≤ 0 := by nlinarith [hlam.1]
    have hfcomb : lam * (Int.floor ζ : ℝ) + (1 - lam) * (Int.floor δ : ℝ) ≤ 0 := by
      nlinarith [hlam.1]
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        α * (lam * ζ + (1 - lam) * δ) + (lam * E ζ + (1 - lam) * E δ) := by
      change α * δ + (Int.floor δ : ℝ) +
          lam * ((α * ζ + (Int.floor ζ : ℝ)) - (α * δ + (Int.floor δ : ℝ))) = _; ring
    change α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ≤ 0
    rw [hp]; dsimp [E]; nlinarith [hα.1]
  have hsl : IsSLUEPreinvexOn E Ψ S h := by
    refine isSLUEPreinvexOn_iff.mpr ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hζ' : ζ ≤ 0 := hζ
    have hδ' : δ ≤ 0 := hδ
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        α * (lam * ζ + (1 - lam) * δ) + (lam * E ζ + (1 - lam) * E δ) := by
      change α * δ + (Int.floor δ : ℝ) +
          lam * ((α * ζ + (Int.floor ζ : ℝ)) - (α * δ + (Int.floor δ : ℝ))) = _; ring
    rw [hp, domLe_convexCombo_iff hlam]; dsimp [h]
    have hcomb : lam * ζ + (1 - lam) * δ ≤ 0 := by nlinarith [hlam.1]
    constructor <;> nlinarith [hα.1, hcomb]
  refine ⟨hsl, isPSLUEPreinvexOn_of_isSLUEPreinvexOn_strictEndpoints hsl ?_⟩
  intro ζ _ δ _ hlt
  rw [NonemptyInterval.domLt_iff_domLe_and_ne, NonemptyInterval.domLe_iff] at hlt
  rcases hlt with ⟨⟨hf, _⟩, hne⟩
  dsimp [h] at hf ⊢
  have hltE : E ζ < E δ := lt_of_le_of_ne hf fun heq ↦ hne (by dsimp [h]; rw [heq])
  exact ⟨hltE, by linarith⟩

end PseudoPreinvex

/-! ### Pointwise LU-supremum closure -/

section SupremumClosure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `h` is the pointwise LU-supremum on `S` of a family `{hFam j}` of strongly
LU-`E`-preinvex functions on a strongly `E`-invex set `S`, then `h` is strongly LU-`E`-preinvex
on `S`. -/
theorem isSLUEPreinvexOn_of_isLUSup {ι : Type*} {E : V → V} {Ψ : V → V → V} {S : Set V}
    {hFam : ι → V → NonemptyInterval ℝ} {h : V → NonemptyInterval ℝ}
    (hS : IsStronglyEInvexSet E Ψ S) (hh : ∀ j : ι, IsSLUEPreinvexOn E Ψ S (hFam j))
    (hsup : ∀ x ∈ S, NonemptyInterval.IsLUSup (Set.range (fun j ↦ hFam j x)) (h x)) :
    IsSLUEPreinvexOn E Ψ S h := by
  refine isSLUEPreinvexOn_iff.mpr ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  set p := α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)
  have hp : p ∈ S := (isStronglyEInvexSet_iff.mp hS) hζ hδ hα hlam
  have hEζ : E ζ ∈ S := hS.mapsTo hζ
  have hEδ : E δ ∈ S := hS.mapsTo hδ
  have hsup_p := (NonemptyInterval.isLUSup_iff _ _).mp (hsup p hp)
  have hsup_ζ := (NonemptyInterval.isLUSup_iff _ _).mp (hsup (E ζ) hEζ)
  have hsup_δ := (NonemptyInterval.isLUSup_iff _ _).mp (hsup (E δ) hEδ)
  refine hsup_p.2 ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) ?_
  rw [NonemptyInterval.isLUUB_iff]
  rintro _ ⟨j, rfl⟩
  exact NonemptyInterval.domLe_trans ((hh j).apply_le hζ hδ hα hlam)
    (NonemptyInterval.domLe_linear_combination hlam.1 (sub_nonneg.mpr hlam.2)
      ((NonemptyInterval.isLUUB_iff _ _).mp hsup_ζ.1 _ ⟨j, rfl⟩)
      ((NonemptyInterval.isLUUB_iff _ _).mp hsup_δ.1 _ ⟨j, rfl⟩))

end SupremumClosure

/-! ### $G$-strongly $\mathcal{E}$-invex sets and epigraph characterization -/

section EpigraphCharacterization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset `T ⊆ V × NonemptyInterval ℝ` is `G`-strongly `E`-invex with respect to `(E, E₀, Ψ)`
if `(α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ),
  (E₀ I₁).smulReal lam + (E₀ I₂).smulReal (1 - lam)) ∈ T`
for all `(ζ, I₁), (δ, I₂) ∈ T` and `α, lam ∈ [0, 1]`. -/
def IsGSEInvexSet (E : V → V) (E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (Ψ : V → V → V) (T : Set (V × NonemptyInterval ℝ)) : Prop :=
  ∀ ⦃ζ I₁⦄, (ζ, I₁) ∈ T → ∀ ⦃δ I₂⦄, (δ, I₂) ∈ T → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
    ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ),
        (E₀ I₁).smulReal lam + (E₀ I₂).smulReal (1 - lam)) ∈ T

theorem isGSEInvexSet_def (E : V → V) (E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (Ψ : V → V → V) (T : Set (V × NonemptyInterval ℝ)) :
    IsGSEInvexSet E E₀ Ψ T =
      (∀ ⦃ζ I₁⦄, (ζ, I₁) ∈ T → ∀ ⦃δ I₂⦄, (δ, I₂) ∈ T → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ),
            (E₀ I₁).smulReal lam + (E₀ I₂).smulReal (1 - lam)) ∈ T) :=
  (rfl)

@[simp, grind =]
theorem isGSEInvexSet_iff {E : V → V} {E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {Ψ : V → V → V} {T : Set (V × NonemptyInterval ℝ)} :
    IsGSEInvexSet E E₀ Ψ T ↔
      ∀ ⦃ζ I₁⦄, (ζ, I₁) ∈ T → ∀ ⦃δ I₂⦄, (δ, I₂) ∈ T → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ),
            (E₀ I₁).smulReal lam + (E₀ I₂).smulReal (1 - lam)) ∈ T :=
  Iff.rfl

/-- The LU-epigraph of an interval-valued function `h : V → NonemptyInterval ℝ` over `S`:
`{(ζ, I) | ζ ∈ S ∧ (h ζ).domLe I}`. -/
def luEpigraph (S : Set V) (h : V → NonemptyInterval ℝ) : Set (V × NonemptyInterval ℝ) :=
  {p | p.1 ∈ S ∧ (h p.1).domLe p.2}

omit [AddCommGroup V] [Module ℝ V] in
theorem luEpigraph_def (S : Set V) (h : V → NonemptyInterval ℝ) :
    luEpigraph S h = {p | p.1 ∈ S ∧ (h p.1).domLe p.2} :=
  (rfl)

omit [AddCommGroup V] [Module ℝ V] in
@[simp, grind =]
theorem mem_luEpigraph_iff {S : Set V} {h : V → NonemptyInterval ℝ}
    {p : V × NonemptyInterval ℝ} :
    p ∈ luEpigraph S h ↔ p.1 ∈ S ∧ (h p.1).domLe p.2 :=
  Iff.rfl

/-- A set `S ⊆ V` is strongly `E`-invex with respect to `Ψ` if and only if the cylinder
`S ×ˢ Set.univ` is `G`-strongly `E`-invex with respect to `(E, E₀, Ψ)`. -/
theorem isStronglyEInvexSet_iff_prod_isGSEInvexSet {E : V → V}
    {E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ} {Ψ : V → V → V} {S : Set V} :
    IsStronglyEInvexSet E Ψ S ↔
      IsGSEInvexSet E E₀ Ψ (S ×ˢ (Set.univ : Set (NonemptyInterval ℝ))) := by
  constructor
  · intro hS ζ I₁ h₁ δ I₂ h₂ α hα lam hlam
    exact ⟨(isStronglyEInvexSet_iff.mp hS) h₁.1 h₂.1 hα hlam, trivial⟩
  · intro hG
    rw [isStronglyEInvexSet_iff]
    intro ζ hζ δ hδ α hα lam hlam
    exact (hG (I₁ := (0 : NonemptyInterval ℝ)) ⟨hζ, trivial⟩
      (I₂ := (0 : NonemptyInterval ℝ)) ⟨hδ, trivial⟩ hα hlam).1

/-- Converse of the epigraph characterization: if `luEpigraph S h` is `G`-strongly `E`-invex
and `E₀ (h ζ) = h (E ζ)` on `S`, then `h` is strongly LU-`E`-preinvex on `S`. -/
theorem theorem3_6_converse {E : V → V} {E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {Ψ : V → V → V} {S : Set V} {h : V → NonemptyInterval ℝ}
    (hG : IsGSEInvexSet E E₀ Ψ (luEpigraph S h)) (hcomm : ∀ ζ ∈ S, E₀ (h ζ) = h (E ζ)) :
    IsSLUEPreinvexOn E Ψ S h := by
  rw [isSLUEPreinvexOn_iff, isStronglyEInvexSet_iff]
  refine ⟨fun ζ hζ δ hδ α hα lam hlam ↦ ?_, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  · exact (hG ⟨hζ, NonemptyInterval.domLe_refl (h ζ)⟩
      ⟨hδ, NonemptyInterval.domLe_refl (h δ)⟩ hα hlam).1
  · have hmem := hG ⟨hζ, NonemptyInterval.domLe_refl (h ζ)⟩
      ⟨hδ, NonemptyInterval.domLe_refl (h δ)⟩ hα hlam
    rw [mem_luEpigraph_iff] at hmem
    simpa only [hcomm ζ hζ, hcomm δ hδ] using hmem.2

/-- Counterexample refuting the forward direction of the epigraph characterization without
LU-monotonicity of `E₀`: on `S = Set.univ : Set ℝ` with `E = id`, `Ψ u v = u - v`, `h _ = 0`,
the surjective involution `E₀` swapping `[0, 1]` and `[-1, -1]` satisfies
`E₀ (h ζ + pure t) = h (E ζ) + pure t` for all `t ≥ 0` and `h` is strongly LU-`E`-preinvex, yet
`luEpigraph S h` is not `G`-strongly `E`-invex. -/
theorem theorem3_6_forward_counterexample :
    let u₀ : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
    let v₀ : NonemptyInterval ℝ := NonemptyInterval.pure (-1)
    let E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ := fun I ↦
      if I = u₀ then v₀ else if I = v₀ then u₀ else I
    let E : ℝ → ℝ := id
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let h : ℝ → NonemptyInterval ℝ := fun _ ↦ 0
    Function.Surjective E₀ ∧
      (∀ (ζ t : ℝ), 0 ≤ t → E₀ (h ζ + NonemptyInterval.pure t) =
        h (E ζ) + NonemptyInterval.pure t) ∧
      IsSLUEPreinvexOn E Ψ Set.univ h ∧
      ¬ IsGSEInvexSet E E₀ Ψ (luEpigraph Set.univ h) := by
  classical
  intro u₀ v₀ E₀ E Ψ h
  have huv : u₀ ≠ v₀ := by
    intro heq
    have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq
    dsimp [u₀, v₀] at hfst
    simp only [NonemptyInterval.pure_fst] at hfst
    norm_num at hfst
  have hinv : ∀ I, E₀ (E₀ I) = I := by
    intro I
    dsimp [E₀]
    by_cases h1 : I = u₀
    · subst h1
      simp [huv.symm]
    · by_cases h2 : I = v₀
      · subst h2
        simp [huv.symm]
      · simp [h1, h2]
  refine ⟨fun I ↦ ⟨E₀ I, hinv I⟩, fun ζ t ht ↦ ?_,
    isSLUEPreinvexOn_zero_iff.mpr isStronglyEInvexSet_univ, ?_⟩
  · dsimp [E₀, h, E]
    simp only [zero_add]
    have hne1 : NonemptyInterval.pure t ≠ u₀ := by
      intro heq
      have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq
      have hsnd := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) heq
      dsimp [u₀] at hfst hsnd
      simp only [NonemptyInterval.pure_fst, NonemptyInterval.pure_snd] at hfst hsnd
      linarith
    have hne2 : NonemptyInterval.pure t ≠ v₀ := by
      intro heq
      have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq
      dsimp [v₀] at hfst
      simp only [NonemptyInterval.pure_fst] at hfst
      linarith
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne1),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne2)]
  · intro hG
    have hu₀ : ((0 : ℝ), u₀) ∈ luEpigraph Set.univ h := by
      refine ⟨trivial, ?_⟩
      rw [NonemptyInterval.domLe_iff]
      dsimp [h, u₀]
      norm_num
    have hmem := hG hu₀ hu₀ (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
      (lam := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    have hE₀u : E₀ u₀ = v₀ := by
      dsimp [E₀]
      simp
    rw [mem_luEpigraph_iff] at hmem
    have hle := hmem.2
    dsimp only at hle
    rw [hE₀u, NonemptyInterval.smulReal_zero, zero_add, sub_zero, NonemptyInterval.smulReal_one,
      NonemptyInterval.domLe_iff] at hle
    have hfst := hle.1
    dsimp [h, v₀] at hfst
    simp only [NonemptyInterval.pure_fst] at hfst
    norm_num at hfst

/-- Sharp repaired epigraph characterization: when `E₀` is LU-monotone and satisfies
`E₀ (h ζ) = h (E ζ)` on `S`, `h` is strongly LU-`E`-preinvex on `S` if and only if
`luEpigraph S h` is `G`-strongly `E`-invex with respect to `(E, E₀, Ψ)`. -/
theorem isSLUEPreinvexOn_iff_isGSEInvexSet_luEpigraph {E : V → V}
    {E₀ : NonemptyInterval ℝ → NonemptyInterval ℝ} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hmono : NonemptyInterval.IsLUMonotone E₀)
    (hcomm : ∀ ζ ∈ S, E₀ (h ζ) = h (E ζ)) :
    IsSLUEPreinvexOn E Ψ S h ↔ IsGSEInvexSet E E₀ Ψ (luEpigraph S h) := by
  refine ⟨fun hh ζ I₁ h₁ δ I₂ h₂ α hα lam hlam ↦ ?_, fun hG ↦ theorem3_6_converse hG hcomm⟩
  have h1 : (h (E ζ)).domLe (E₀ I₁) := by
    rw [← hcomm ζ h₁.1]
    exact hmono.mono h₁.2
  have h2 : (h (E δ)).domLe (E₀ I₂) := by
    rw [← hcomm δ h₂.1]
    exact hmono.mono h₂.2
  exact ⟨(isStronglyEInvexSet_iff.mp hh.isStronglyEInvexSet) h₁.1 h₂.1 hα hlam,
    NonemptyInterval.domLe_trans (hh.apply_le h₁.1 h₂.1 hα hlam)
      (NonemptyInterval.domLe_linear_combination hlam.1 (sub_nonneg.mpr hlam.2) h1 h2)⟩

end EpigraphCharacterization

/-! ### LU-monotonicity, composition closure, and sublevel sets -/

section CompositionAndSublevel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Nonnegative scalar multiplication `u ↦ u.smulReal α` (`α ≥ 0`) on `NonemptyInterval ℝ` is
LU-monotone. -/
theorem ex3_4_smul_isLUMonotone {α : ℝ} (hα : 0 ≤ α) :
    NonemptyInterval.IsLUMonotone (fun u : NonemptyInterval ℝ ↦ u.smulReal α) :=
  NonemptyInterval.isLUMonotone_smulReal_of_nonneg hα

/-- Counterexample refuting composition closure under only LU-monotonicity and positive
homogeneity (without LU-subadditivity): on `S = (-∞, 0]` with `E = id`, `Ψ u v = u - v`,
`h x = pure (x + 1)` is strongly LU-`E`-preinvex and `φ [a, b] = [min a 0, min b 0]` is both
LU-monotone and positively homogeneous, yet `φ ∘ h` is not strongly LU-`E`-preinvex (tested at
`ζ = 0, δ = -2, α = 0, λ = 1/2`). -/
theorem comp_isLUMonotone_isPosHomogeneous_counterexample :
    let S : Set ℝ := Set.Iic 0
    let E : ℝ → ℝ := id
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    let h : ℝ → NonemptyInterval ℝ := fun x ↦ NonemptyInterval.pure (x + 1)
    let φ : NonemptyInterval ℝ → NonemptyInterval ℝ := fun u ↦
      ⟨(min u.fst 0, min u.snd 0), min_le_min u.fst_le_snd le_rfl⟩
    IsSLUEPreinvexOn E Ψ S h ∧
      NonemptyInterval.IsLUMonotone φ ∧
      NonemptyInterval.IsPosHomogeneous φ ∧
      ¬ IsSLUEPreinvexOn E Ψ S (φ ∘ h) := by
  intro S E Ψ h φ
  have hS : IsStronglyEInvexSet E Ψ S := isStronglyEInvexSet_Iic_zero
  have hh : IsSLUEPreinvexOn E Ψ S h := by
    refine isSLUEPreinvexOn_iff.mpr ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hζ' : ζ ≤ 0 := hζ
    have hδ' : δ ≤ 0 := hδ
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        (1 + α) * (lam * ζ + (1 - lam) * δ) := by
      dsimp [E, Ψ]
      ring
    rw [hp, NonemptyInterval.domLe_iff]
    simp only [NonemptyInterval.fst_add, NonemptyInterval.snd_add,
      NonemptyInterval.fst_smulReal_of_nonneg hlam.1,
      NonemptyInterval.snd_smulReal_of_nonneg hlam.1,
      NonemptyInterval.fst_smulReal_of_nonneg h1,
      NonemptyInterval.snd_smulReal_of_nonneg h1]
    dsimp [h, E]
    simp only [NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
    have hcomb : lam * ζ + (1 - lam) * δ ≤ 0 := by nlinarith [hlam.1]
    constructor <;> nlinarith [hα.1]
  have hmono : NonemptyInterval.IsLUMonotone φ := by
    refine ⟨fun u v huv ↦ ?_⟩
    rw [NonemptyInterval.domLe_iff] at huv ⊢
    dsimp [φ]
    exact ⟨min_le_min huv.1 le_rfl, min_le_min huv.2 le_rfl⟩
  have hhom : NonemptyInterval.IsPosHomogeneous φ := by
    refine ⟨fun c hc u ↦ ?_⟩
    apply NonemptyInterval.ext
    apply Prod.ext
    · change min (u.smulReal c).fst 0 = ((φ u).smulReal c).fst
      rw [NonemptyInterval.fst_smulReal_of_nonneg hc, NonemptyInterval.fst_smulReal_of_nonneg hc]
      dsimp [φ]
      rw [mul_min_of_nonneg _ _ hc, mul_zero]
    · change min (u.smulReal c).snd 0 = ((φ u).smulReal c).snd
      rw [NonemptyInterval.snd_smulReal_of_nonneg hc, NonemptyInterval.snd_smulReal_of_nonneg hc]
      dsimp [φ]
      rw [mul_min_of_nonneg _ _ hc, mul_zero]
  refine ⟨hh, hmono, hhom, fun hcomp ↦ ?_⟩
  have hle := hcomp.apply_le (ζ := (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 0)
    (δ := (-2 : ℝ)) (by norm_num : (-2 : ℝ) ≤ 0)
    (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    (lam := (1 / 2 : ℝ)) (by constructor <;> norm_num)
  rw [NonemptyInterval.domLe_iff] at hle
  have hfst := hle.1
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsub : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) := by norm_num
  simp only [NonemptyInterval.fst_add, NonemptyInterval.fst_smulReal_of_nonneg hhalf,
    NonemptyInterval.fst_smulReal_of_nonneg hsub] at hfst
  dsimp [Function.comp_def, φ, h, E, Ψ] at hfst
  norm_num at hfst

/-- Sharp repaired composition closure: if `h` is strongly LU-`E`-preinvex on `S` and
`φ : NonemptyInterval ℝ → NonemptyInterval ℝ` is LU-monotone, positively homogeneous, and
LU-subadditive, then `φ ∘ h` is strongly LU-`E`-preinvex on `S`. -/
theorem IsSLUEPreinvexOn.comp_isLUMonotone_isPosHomogeneous {E : V → V} {Ψ : V → V → V}
    {S : Set V} {h : V → NonemptyInterval ℝ} {φ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hh : IsSLUEPreinvexOn E Ψ S h) (hmono : NonemptyInterval.IsLUMonotone φ)
    (hhom : NonemptyInterval.IsPosHomogeneous φ)
    (hsub : ∀ u v : NonemptyInterval ℝ, (φ (u + v)).domLe (φ u + φ v)) :
    IsSLUEPreinvexOn E Ψ S (φ ∘ h) := by
  refine isSLUEPreinvexOn_iff.mpr ⟨hh.isStronglyEInvexSet, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  refine NonemptyInterval.domLe_trans (hmono.mono (hh.apply_le hζ hδ hα hlam)) ?_
  have hle := hsub ((h (E ζ)).smulReal lam) ((h (E δ)).smulReal (1 - lam))
  rwa [hhom.smulReal_of_nonneg hlam.1, hhom.smulReal_of_nonneg h1] at hle

/-- Corollary: multiplying a strongly LU-`E`-preinvex function by a nonnegative scalar preserves
strong LU-`E`-preinvexity. -/
theorem IsSLUEPreinvexOn.smulReal_of_nonneg {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h) {c : ℝ} (hc : 0 ≤ c) :
    IsSLUEPreinvexOn E Ψ S (fun x ↦ (h x).smulReal c) :=
  hh.comp_isLUMonotone_isPosHomogeneous (ex3_4_smul_isLUMonotone hc)
    (NonemptyInterval.isPosHomogeneous_smulReal c)
    (fun u v ↦ by rw [NonemptyInterval.smulReal_add]; exact NonemptyInterval.domLe_refl _)

/-- Sublevel-set invexity: if every constraint function `g j` (`j : ι`) is strongly
LU-`E`-preinvex on `Set.univ` and `E` maps the feasible sublevel set
`S = {ζ | ∀ j, (g j ζ).domLe 0}` into itself, then `S` is strongly `E`-invex with respect to
`Ψ`. -/
theorem isStronglyEInvexSet_sublevel {ι : Type*} {E : V → V} {Ψ : V → V → V}
    {g : ι → V → NonemptyInterval ℝ} (hg : ∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j))
    (hE : E '' {ζ : V | ∀ j, (g j ζ).domLe 0} ⊆ {ζ : V | ∀ j, (g j ζ).domLe 0}) :
    IsStronglyEInvexSet E Ψ {ζ : V | ∀ j, (g j ζ).domLe 0} := by
  rw [isStronglyEInvexSet_iff]
  intro ζ hζ δ hδ α hα lam hlam j
  have hEζ : (g j (E ζ)).domLe 0 := hE ⟨ζ, hζ, rfl⟩ j
  have hEδ : (g j (E δ)).domLe 0 := hE ⟨δ, hδ, rfl⟩ j
  have hcomb : ((g j (E ζ)).smulReal lam + (g j (E δ)).smulReal (1 - lam)).domLe 0 := by
    have hle := NonemptyInterval.domLe_linear_combination hlam.1 (sub_nonneg.mpr hlam.2) hEζ hEδ
    simpa only [NonemptyInterval.zero_smulReal, add_zero] using hle
  exact NonemptyInterval.domLe_trans ((hg j).apply_le trivial trivial hα hlam) hcomb

/-- Finite-index specialization of `isStronglyEInvexSet_sublevel` for `Fin m` constraints. -/
theorem isStronglyEInvexSet_sublevel_fin {m : ℕ} {E : V → V} {Ψ : V → V → V}
    {g : Fin m → V → NonemptyInterval ℝ} (hg : ∀ j, IsSLUEPreinvexOn E Ψ Set.univ (g j))
    (hE : E '' {ζ : V | ∀ j, (g j ζ).domLe 0} ⊆ {ζ : V | ∀ j, (g j ζ).domLe 0}) :
    IsStronglyEInvexSet E Ψ {ζ : V | ∀ j, (g j ζ).domLe 0} :=
  isStronglyEInvexSet_sublevel hg hE

end CompositionAndSublevel

end Papers.arxiv_2602_23704
