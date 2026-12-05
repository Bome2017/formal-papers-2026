module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian
   Zhang, "Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4", arXiv:2604.23211 (v1),
   https://arxiv.org/abs/2604.23211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23211.MomentGraph

/-!
# Combinatorial Curve Neighborhoods and Computable Extraction (arXiv:2604.23211)

Algebraic candidate sets `Ad u d`, finiteness bounds and existence of Bruhat-maximal elements,
combinatorial curve neighborhoods `CurveNeighborhood u d` in the moment graph of `DihedralGroup 0`,
Mihalcea--Norton's main characterization theorem (`main_theorem`), equivalence between
length-increasing and general moment-graph chain neighborhoods, and the verified computable
`Finset` realization (`curveNeighborhoodComputable`).

## Main declarations

* `Papers.arxiv_2604_23211.IncreasingReachableInDegree`,
  `Papers.arxiv_2604_23211.ReachableInDegree`,
  `Papers.arxiv_2604_23211.IsBruhatMaximalIn`,
  `Papers.arxiv_2604_23211.isBruhatMaximalIn_iff_forall_not_length_lt`:
  moment-graph reachability in degree `≤ d` and Bruhat-order maximality.
* `Papers.arxiv_2604_23211.Ad`, `Papers.arxiv_2604_23211.length_le_of_mem_Ad`,
  `Papers.arxiv_2604_23211.length_lt_limit_of_mem_Ad`,
  `Papers.arxiv_2604_23211.exists_max_in_Ad`:
  the algebraic set `𝒜_d(u)`, explicit length bounds, and existence of Bruhat-maximal elements.
* `Papers.arxiv_2604_23211.CurveNeighborhood`,
  `Papers.arxiv_2604_23211.mem_Ad_or_exists_mem_Ad_length_lt`,
  `Papers.arxiv_2604_23211.exists_mem_Ad_of_hasMomentChain`,
  `Papers.arxiv_2604_23211.main_theorem`,
  `Papers.arxiv_2604_23211.curveNeighborhood_eq_generalChain`,
  `Papers.arxiv_2604_23211.curveNeighborhood_nonempty`:
  combinatorial curve neighborhoods `Γ_d(u)`, descent-reduction dichotomy, Mihalcea--Norton's main
  formula, equality of increasing-chain and general-chain neighborhoods, and nonemptiness.
* `Papers.arxiv_2604_23211.cLength`, `Papers.arxiv_2604_23211.enumerateDList`,
  `Papers.arxiv_2604_23211.enumerateD`, `Papers.arxiv_2604_23211.mem_enumerateD_iff_length_le`,
  `Papers.arxiv_2604_23211.adFinset`, `Papers.arxiv_2604_23211.mem_adFinset_iff`,
  `Papers.arxiv_2604_23211.curveNeighborhoodComputable`,
  `Papers.arxiv_2604_23211.coe_curveNeighborhoodComputable`,
  `Papers.arxiv_2604_23211.curveNeighborhoodComputable_one_two_two`,
  `Papers.arxiv_2604_23211.curveNeighborhoodComputable_s0_two_three`,
  `Papers.arxiv_2604_23211.sr_neg_three_notMem_curveNeighborhood_s0_two_three`,
  `Papers.arxiv_2604_23211.curveNeighborhoodComputable_s0_three_three`:
  computable finite-set filtration, formal equivalence with `CurveNeighborhood`, and concrete
  evaluation checks.

## Source correspondence

Formalizes the curve-neighborhood and computability sections of
`main.tex` (`arXiv:2604.23211v1`):
* Section 2.2, Definition 1: `CurveNeighborhood` (`Γ_d(u)`) and `curveNeighborhood_eq_generalChain`.
* Section 2.2, equation (3): `Ad` (`𝒜_d(u)`).
* Section 2.2, Theorem 1 & Section 4.1 (`main_theorem`): `main_theorem` and `exists_max_in_Ad`.
* Section 4.2: `cLength`, `enumerateDList`, `enumerateD`, `adFinset`, `curveNeighborhoodComputable`,
  `coe_curveNeighborhoodComputable`, and concrete evaluation identities.

## Formalization notes

In Section 4.2 (`main.tex:223-224`), the inline comment `-- Output: {sr(-3)}` above
`#eval CurveNeighborhood_computable s0 ⟨2, 3⟩` is a comment slip: for `u = s₀` and `d = (2, 3)`,
every reachable vertex has Coxeter length at most `1 + 2 + 3 = 6` whereas `sr(-3)` has length `7`
(`sr_neg_three_notMem_curveNeighborhood_s0_two_three`). The exact value is `{r(3)}`
(`curveNeighborhoodComputable_s0_two_three`), while `{sr(-3)}` is the neighborhood at `d = (3, 3)`
(`curveNeighborhoodComputable_s0_three_three`). See `Papers/arxiv_2604_23211/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2604_23211

open DihedralGroup

/-! ### Reachability in bounded degree and Bruhat maximality -/

/-- Set of vertices reachable from `u` via an increasing moment-graph chain of degree `d' ≤ d`. -/
def IncreasingReachableInDegree (u : DihedralGroup 0) (d : Degree) : Set (DihedralGroup 0) :=
  {v | ∃ d' : Degree, d' ≤ d ∧ HasIncreasingChain u v d'}

/-- Unfolding identity for `IncreasingReachableInDegree`. -/
theorem increasingReachableInDegree_def (u : DihedralGroup 0) (d : Degree) :
    IncreasingReachableInDegree u d = {v | ∃ d' : Degree, d' ≤ d ∧ HasIncreasingChain u v d'} :=
  rfl

@[simp, grind =]
theorem mem_increasingReachableInDegree_iff {u v : DihedralGroup 0} {d : Degree} :
    v ∈ IncreasingReachableInDegree u d ↔ ∃ d' : Degree, d' ≤ d ∧ HasIncreasingChain u v d' :=
  Iff.rfl

/-- Set of vertices reachable from `u` via a general moment-graph chain of degree `d' ≤ d`. -/
def ReachableInDegree (u : DihedralGroup 0) (d : Degree) : Set (DihedralGroup 0) :=
  {v | ∃ d' : Degree, d' ≤ d ∧ HasMomentChain u v d'}

/-- Unfolding identity for `ReachableInDegree`. -/
theorem reachableInDegree_def (u : DihedralGroup 0) (d : Degree) :
    ReachableInDegree u d = {v | ∃ d' : Degree, d' ≤ d ∧ HasMomentChain u v d'} :=
  rfl

@[simp, grind =]
theorem mem_reachableInDegree_iff {u v : DihedralGroup 0} {d : Degree} :
    v ∈ ReachableInDegree u d ↔ ∃ d' : Degree, d' ≤ d ∧ HasMomentChain u v d' :=
  Iff.rfl

/-- `w` is maximal in `S` with respect to the Bruhat partial order on `DihedralGroup 0`. -/
def IsBruhatMaximalIn (w : DihedralGroup 0) (S : Set (DihedralGroup 0)) : Prop :=
  w ∈ S ∧ ∀ w' ∈ S, infiniteCoxeterSystem.BruhatLE w w' → w' = w

/-- Unfolding identity for `IsBruhatMaximalIn`. -/
theorem isBruhatMaximalIn_def (w : DihedralGroup 0) (S : Set (DihedralGroup 0)) :
    IsBruhatMaximalIn w S = (w ∈ S ∧ ∀ w' ∈ S, infiniteCoxeterSystem.BruhatLE w w' → w' = w) :=
  rfl

@[simp, grind =]
theorem isBruhatMaximalIn_iff {w : DihedralGroup 0} {S : Set (DihedralGroup 0)} :
    IsBruhatMaximalIn w S ↔ w ∈ S ∧ ∀ w' ∈ S, infiniteCoxeterSystem.BruhatLE w w' → w' = w :=
  Iff.rfl

/-- In `DihedralGroup 0`, Bruhat maximality in `S` is equivalent to having no strictly longer
element in `S`. -/
theorem isBruhatMaximalIn_iff_forall_not_length_lt (w : DihedralGroup 0)
    (S : Set (DihedralGroup 0)) :
    IsBruhatMaximalIn w S ↔
      w ∈ S ∧ ∀ w' ∈ S, ¬ (infiniteCoxeterSystem.length w < infiniteCoxeterSystem.length w') := by
  rw [isBruhatMaximalIn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w' hw' hlt ↦ ?_, fun h w' hw' hle ↦ ?_⟩
  · have hEq : w' = w :=
      h w' hw' ((bruhatLE_iff_eq_or_length_lt w w').mpr (Or.inr hlt))
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  · rcases (bruhatLE_iff_eq_or_length_lt w w').mp hle with rfl | hlt
    · rfl
    · exact absurd hlt (h w' hw')

/-! ### Algebraic candidate set `𝒜_d(u)` and existence of maximal elements -/

/-- The algebraic set `𝒜_d(u) = {w ∈ D∞ | ℓ(u * w) = ℓ(u) + ℓ(w) ∧ φ(w) ≤ d}`. -/
def Ad (u : DihedralGroup 0) (d : Degree) : Set (DihedralGroup 0) :=
  {w | infiniteCoxeterSystem.length (u * w) =
    infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length w ∧ wordDegree w ≤ d}

/-- Unfolding identity for `Ad`. -/
theorem ad_def (u : DihedralGroup 0) (d : Degree) :
    Ad u d = {w | infiniteCoxeterSystem.length (u * w) =
      infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length w ∧ wordDegree w ≤ d} :=
  rfl

@[simp, grind =]
theorem mem_ad_iff {u w : DihedralGroup 0} {d : Degree} :
    w ∈ Ad u d ↔
      infiniteCoxeterSystem.length (u * w) =
        infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length w ∧ wordDegree w ≤ d :=
  Iff.rfl

/-- The identity element `1` always belongs to `Ad u d`. -/
theorem one_mem_ad (u : DihedralGroup 0) (d : Degree) : 1 ∈ Ad u d := by
  rw [mem_ad_iff, mul_one, infiniteCoxeterSystem.length_one, add_zero, wordDegree_one,
    Degree.le_iff]
  exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩

/-- Every element `w ∈ Ad u d` has Coxeter length bounded by `d.a + d.b`. -/
theorem length_le_of_mem_Ad {u w : DihedralGroup 0} {d : Degree} (hw : w ∈ Ad u d) :
    infiniteCoxeterSystem.length w ≤ d.a + d.b := by
  have hdeg := (mem_ad_iff.mp hw).2
  rw [Degree.le_iff] at hdeg
  rw [length_eq_wordDegree_sum]
  omega

/-- Every element `w ∈ Ad u d` has Coxeter length strictly below the search bound
`d.a + d.b + 1`. -/
theorem length_lt_limit_of_mem_Ad {u w : DihedralGroup 0} {d : Degree} (hw : w ∈ Ad u d) :
    infiniteCoxeterSystem.length w < d.a + d.b + 1 :=
  Nat.lt_succ_of_le (length_le_of_mem_Ad hw)

private lemma exists_max_in_Ad_aux (u : DihedralGroup 0) (d : Degree) :
    ∀ (k : ℕ) {z : DihedralGroup 0},
      z ∈ Ad u d → d.a + d.b - infiniteCoxeterSystem.length z ≤ k →
      ∃ w, IsBruhatMaximalIn w (Ad u d) ∧ infiniteCoxeterSystem.BruhatLE z w
  | 0, z, hz, hk => by
    have hlen_le := length_le_of_mem_Ad hz
    refine ⟨z, ?_, infiniteCoxeterSystem.bruhatLE_refl z⟩
    rw [isBruhatMaximalIn_iff_forall_not_length_lt]
    refine ⟨hz, fun w' hw' hlt ↦ ?_⟩
    have hw'_le := length_le_of_mem_Ad hw'
    omega
  | k + 1, z, hz, hk => by
    by_cases hmax : IsBruhatMaximalIn z (Ad u d)
    · exact ⟨z, hmax, infiniteCoxeterSystem.bruhatLE_refl z⟩
    · rw [isBruhatMaximalIn_iff_forall_not_length_lt] at hmax
      push Not at hmax
      obtain ⟨z', hz', hlt⟩ := hmax hz
      have hz'_le := length_le_of_mem_Ad hz'
      obtain ⟨w, hw_max, hz'w⟩ :=
        exists_max_in_Ad_aux u d k hz' (by omega)
      exact ⟨w, hw_max,
        ((bruhatLE_iff_eq_or_length_lt z z').mpr (Or.inr hlt)).trans hz'w⟩

/-- Every element `z ∈ Ad u d` lies below some Bruhat-maximal element `w` of `Ad u d`. -/
theorem exists_max_in_Ad (u : DihedralGroup 0) (d : Degree) {z : DihedralGroup 0}
    (hz : z ∈ Ad u d) :
    ∃ w, IsBruhatMaximalIn w (Ad u d) ∧ infiniteCoxeterSystem.BruhatLE z w :=
  exists_max_in_Ad_aux u d (d.a + d.b - infiniteCoxeterSystem.length z) hz le_rfl

/-- Every algebraic set `Ad u d` admits at least one Bruhat-maximal element. -/
theorem exists_isBruhatMaximalIn_ad (u : DihedralGroup 0) (d : Degree) :
    ∃ w, IsBruhatMaximalIn w (Ad u d) := by
  obtain ⟨w, hw, _⟩ := exists_max_in_Ad u d (one_mem_ad u d)
  exact ⟨w, hw⟩

/-! ### Combinatorial curve neighborhoods and Mihalcea--Norton's main theorem -/

/-- Combinatorial curve neighborhood `Γ_d(u)` of `u` at degree `d`: Bruhat-maximal elements among
vertices reachable from `u` by increasing moment-graph chains of degree `d' ≤ d`. -/
def CurveNeighborhood (u : DihedralGroup 0) (d : Degree) : Set (DihedralGroup 0) :=
  {v | IsBruhatMaximalIn v (IncreasingReachableInDegree u d)}

/-- Unfolding identity for `CurveNeighborhood`. -/
theorem curveNeighborhood_def (u : DihedralGroup 0) (d : Degree) :
    CurveNeighborhood u d = {v | IsBruhatMaximalIn v (IncreasingReachableInDegree u d)} :=
  rfl

@[simp, grind =]
theorem mem_curveNeighborhood_iff {u v : DihedralGroup 0} {d : Degree} :
    v ∈ CurveNeighborhood u d ↔ IsBruhatMaximalIn v (IncreasingReachableInDegree u d) :=
  Iff.rfl

/-- Descent-reduction dichotomy: for any `u, z : DihedralGroup 0` with `wordDegree z ≤ d`,
either `z ∈ Ad u d`, or `u` and `z` share a common right/left simple descent `i` whose removal
`w = sᵢ * z` satisfies `w ∈ Ad u d` and `ℓ(u * z) < ℓ(u * w)`. -/
theorem mem_Ad_or_exists_mem_Ad_length_lt {u z : DihedralGroup 0} {d : Degree}
    (hdeg : wordDegree z ≤ d) :
    z ∈ Ad u d ∨
      ∃ w ∈ Ad u d,
        infiniteCoxeterSystem.length (u * z) < infiniteCoxeterSystem.length (u * w) := by
  by_cases hadd :
      infiniteCoxeterSystem.length (u * z) =
        infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length z
  · exact Or.inl (mem_ad_iff.mpr ⟨hadd, hdeg⟩)
  · right
    have hnot_disj :
        ¬ ∀ j : Fin 2, ¬ (infiniteCoxeterSystem.IsRightDescent u j ∧
          infiniteCoxeterSystem.IsLeftDescent z j) :=
      mt (length_mul_eq_add_iff_disjoint_descents u z).mpr hadd
    push Not at hnot_disj
    obtain ⟨i, hu, hz⟩ := hnot_disj
    let z' : DihedralGroup 0 := infiniteCoxeterSystem.simple i * z
    have hz_lt : infiniteCoxeterSystem.length z' + 1 = infiniteCoxeterSystem.length z :=
      infiniteCoxeterSystem.isLeftDescent_iff.mp hz
    have hz'_not_left : ¬ infiniteCoxeterSystem.IsLeftDescent z' i := by
      rw [infiniteCoxeterSystem.isLeftDescent_iff]
      have hss : infiniteCoxeterSystem.simple i * z' = z := by
        simp only [z', infiniteCoxeterSystem.simple_mul_simple_cancel_left]
      rw [hss]
      omega
    have hz'_disj :
        ∀ j : Fin 2, ¬ (infiniteCoxeterSystem.IsRightDescent u j ∧
          infiniteCoxeterSystem.IsLeftDescent z' j) := by
      rintro j ⟨huj, hz'j⟩
      have hji : j = i := isRightDescent_unique huj hu
      subst hji
      exact hz'_not_left hz'j
    have hz'_add :
        infiniteCoxeterSystem.length (u * z') =
          infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length z' :=
      (length_mul_eq_add_iff_disjoint_descents u z').mpr hz'_disj
    have hz'_deg : wordDegree z' ≤ d :=
      (wordDegree_simple_mul_le_of_isLeftDescent hz).trans hdeg
    have huz_eq : (u * infiniteCoxeterSystem.simple i) * z' = u * z := by
      simp only [z', mul_assoc, infiniteCoxeterSystem.simple_mul_simple_cancel_left]
    have hle_uz :
        infiniteCoxeterSystem.length (u * z) ≤
          infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.simple i) +
            infiniteCoxeterSystem.length z' := by
      rw [← huz_eq]
      exact infiniteCoxeterSystem.length_mul_le _ _
    have hu_lt :
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.simple i) + 1 =
          infiniteCoxeterSystem.length u :=
      infiniteCoxeterSystem.isRightDescent_iff.mp hu
    refine ⟨z', mem_ad_iff.mpr ⟨hz'_add, hz'_deg⟩, ?_⟩
    rw [hz'_add]
    omega

/-- Descent-reduction bridge: any vertex `v` reachable from `u` by a moment-graph chain of degree
`d' ≤ d` has length bounded above by `ℓ(u * w)` for some `w ∈ Ad u d`. -/
theorem exists_mem_Ad_of_hasMomentChain {u v : DihedralGroup 0} {d d' : Degree}
    (hd : d' ≤ d) (hc : HasMomentChain u v d') :
    ∃ w ∈ Ad u d, infiniteCoxeterSystem.length v ≤ infiniteCoxeterSystem.length (u * w) := by
  have hdeg : wordDegree (u⁻¹ * v) ≤ d :=
    (wordDegree_inv_mul_le_of_hasMomentChain hc).trans hd
  rcases mem_Ad_or_exists_mem_Ad_length_lt (u := u) hdeg with hz | ⟨w, hw, hlt⟩
  · refine ⟨u⁻¹ * v, hz, ?_⟩
    rw [mul_inv_cancel_left]
  · rw [mul_inv_cancel_left] at hlt
    exact ⟨w, hw, hlt.le⟩

/-- Mihalcea--Norton characterization of combinatorial curve neighborhoods: for any
`u ∈ DihedralGroup 0` and bidegree `d`, `CurveNeighborhood u d` equals the left translate by `u`
of the Bruhat-maximal elements of `Ad u d`. -/
theorem main_theorem (u : DihedralGroup 0) (d : Degree) :
    CurveNeighborhood u d = {v | ∃ w, IsBruhatMaximalIn w (Ad u d) ∧ v = u * w} := by
  ext v
  simp only [mem_curveNeighborhood_iff, isBruhatMaximalIn_iff_forall_not_length_lt,
    mem_increasingReachableInDegree_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨d', hd, hc⟩, hmax⟩
    have hdeg : wordDegree (u⁻¹ * v) ≤ d :=
      (wordDegree_inv_mul_le_of_hasMomentChain hc.toHasMomentChain).trans hd
    rcases mem_Ad_or_exists_mem_Ad_length_lt (u := u) hdeg with hz_ad | ⟨w, hw_ad, hlt⟩
    · obtain ⟨hz_add, _⟩ := mem_ad_iff.mp hz_ad
      have huv : u * (u⁻¹ * v) = v := mul_inv_cancel_left u v
      refine ⟨u⁻¹ * v, ⟨hz_ad, fun w' hw' hlt_w ↦ ?_⟩, huv.symm⟩
      obtain ⟨hw'_add, hw'_deg⟩ := mem_ad_iff.mp hw'
      have huw'_reach : ∃ d'' : Degree, d'' ≤ d ∧ HasIncreasingChain u (u * w') d'' :=
        ⟨wordDegree w', hw'_deg, hasIncreasingChain_mul_of_length_add hw'_add⟩
      apply hmax (u * w') huw'_reach
      rw [← huv, hz_add, hw'_add]
      omega
    · rw [mul_inv_cancel_left] at hlt
      obtain ⟨hw_add, hw_deg⟩ := mem_ad_iff.mp hw_ad
      have huw_reach : ∃ d'' : Degree, d'' ≤ d ∧ HasIncreasingChain u (u * w) d'' :=
        ⟨wordDegree w, hw_deg, hasIncreasingChain_mul_of_length_add hw_add⟩
      exact absurd hlt (hmax (u * w) huw_reach)
  · rintro ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩
    obtain ⟨hw_add, hw_deg⟩ := mem_ad_iff.mp hw_ad
    refine ⟨⟨wordDegree w, hw_deg, hasIncreasingChain_mul_of_length_add hw_add⟩, ?_⟩
    rintro v' ⟨d', hd', hc'⟩ hlt_v
    obtain ⟨w', hw'_ad, hlen_v'w'⟩ := exists_mem_Ad_of_hasMomentChain hd' hc'.toHasMomentChain
    obtain ⟨hw'_add, _⟩ := mem_ad_iff.mp hw'_ad
    apply hw_max w' hw'_ad
    rw [hw_add] at hlt_v
    rw [hw'_add] at hlen_v'w'
    omega

/-- Defining the curve neighborhood via general moment-graph chains (without requiring length
monotonicity along chains) yields the exact same set `CurveNeighborhood u d`. -/
theorem curveNeighborhood_eq_generalChain (u : DihedralGroup 0) (d : Degree) :
    CurveNeighborhood u d = {v | IsBruhatMaximalIn v (ReachableInDegree u d)} := by
  ext v
  rw [main_theorem]
  simp only [Set.mem_ofPred_eq, isBruhatMaximalIn_iff_forall_not_length_lt,
    mem_reachableInDegree_iff]
  constructor
  · rintro ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩
    obtain ⟨hw_add, hw_deg⟩ := mem_ad_iff.mp hw_ad
    refine ⟨⟨wordDegree w, hw_deg,
        (hasIncreasingChain_mul_of_length_add hw_add).toHasMomentChain⟩, ?_⟩
    rintro v' ⟨d', hd', hc'⟩ hlt_v
    obtain ⟨w', hw'_ad, hlen_v'w'⟩ := exists_mem_Ad_of_hasMomentChain hd' hc'
    obtain ⟨hw'_add, _⟩ := mem_ad_iff.mp hw'_ad
    apply hw_max w' hw'_ad
    rw [hw_add] at hlt_v
    rw [hw'_add] at hlen_v'w'
    omega
  · rintro ⟨⟨d', hd, hc⟩, hmax⟩
    have hdeg : wordDegree (u⁻¹ * v) ≤ d :=
      (wordDegree_inv_mul_le_of_hasMomentChain hc).trans hd
    rcases mem_Ad_or_exists_mem_Ad_length_lt (u := u) hdeg with hz_ad | ⟨w, hw_ad, hlt⟩
    · obtain ⟨hz_add, _⟩ := mem_ad_iff.mp hz_ad
      have huv : u * (u⁻¹ * v) = v := mul_inv_cancel_left u v
      refine ⟨u⁻¹ * v, ⟨hz_ad, fun w' hw' hlt_w ↦ ?_⟩, huv.symm⟩
      obtain ⟨hw'_add, hw'_deg⟩ := mem_ad_iff.mp hw'
      have huw'_reach : ∃ d'' : Degree, d'' ≤ d ∧ HasMomentChain u (u * w') d'' :=
        ⟨wordDegree w', hw'_deg, (hasIncreasingChain_mul_of_length_add hw'_add).toHasMomentChain⟩
      apply hmax (u * w') huw'_reach
      rw [← huv, hz_add, hw'_add]
      omega
    · rw [mul_inv_cancel_left] at hlt
      obtain ⟨hw_add, hw_deg⟩ := mem_ad_iff.mp hw_ad
      have huw_reach : ∃ d'' : Degree, d'' ≤ d ∧ HasMomentChain u (u * w) d'' :=
        ⟨wordDegree w, hw_deg, (hasIncreasingChain_mul_of_length_add hw_add).toHasMomentChain⟩
      exact absurd hlt (hmax (u * w) huw_reach)

/-- Every combinatorial curve neighborhood `CurveNeighborhood u d` is nonempty. -/
theorem curveNeighborhood_nonempty (u : DihedralGroup 0) (d : Degree) :
    (CurveNeighborhood u d).Nonempty := by
  obtain ⟨w, hw⟩ := exists_isBruhatMaximalIn_ad u d
  refine ⟨u * w, ?_⟩
  rw [main_theorem]
  exact ⟨w, hw, rfl⟩

/-! ### Computable finite-set filtration and native evaluation -/

/-- Computable length function on `DihedralGroup 0`, coinciding with `infiniteCoxeterSystem.length`.
-/
def cLength : DihedralGroup 0 → ℕ := explicitLength

/-- Unfolding identity for `cLength`. -/
theorem cLength_def (g : DihedralGroup 0) : cLength g = explicitLength g := rfl

/-- `cLength g` agrees with the abstract Coxeter length `infiniteCoxeterSystem.length g`. -/
@[simp, grind =]
theorem cLength_eq_length (g : DihedralGroup 0) :
    cLength g = infiniteCoxeterSystem.length g :=
  (length_infiniteCoxeterSystem_eq_explicitLength g).symm

/-- Enumerates alternating-word products in `DihedralGroup 0` of lengths `0` through `n`. -/
def enumerateDList (n : ℕ) : List (DihedralGroup 0) :=
  (List.range (n + 1)).flatMap fun k ↦
    [infiniteCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (0 : Fin 2) 1 k),
      infiniteCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (1 : Fin 2) 0 k)]

/-- Finite set of all elements of `DihedralGroup 0` of Coxeter length at most `n`. -/
def enumerateD (n : ℕ) : Finset (DihedralGroup 0) :=
  (enumerateDList n).toFinset

/-- Membership in `enumerateD n` characterizes elements of Coxeter length at most `n`. -/
theorem mem_enumerateD_iff_length_le (n : ℕ) (g : DihedralGroup 0) :
    g ∈ enumerateD n ↔ infiniteCoxeterSystem.length g ≤ n := by
  simp only [enumerateD, List.mem_toFinset, enumerateDList, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · rw [← CoxeterSystem.dihedralAltWord_one,
        infiniteCoxeterSystem.length_wordProd_infiniteDihedral_dihedralAltWord]
      omega
    · rw [← CoxeterSystem.dihedralAltWord_zero,
        infiniteCoxeterSystem.length_wordProd_infiniteDihedral_dihedralAltWord]
      omega
  · intro hlen
    refine ⟨infiniteCoxeterSystem.length g, Nat.lt_succ_of_le hlen, ?_⟩
    rcases infiniteCoxeterSystem.eq_wordProd_infiniteDihedral_dihedralAltWord g with hg | hg
    · right
      rw [← CoxeterSystem.dihedralAltWord_zero]
      exact hg
    · left
      rw [← CoxeterSystem.dihedralAltWord_one]
      exact hg

/-- Computable `Finset` realization of `Ad u d` obtained by filtering `enumerateD (d.a + d.b + 1)`.
-/
def adFinset (u : DihedralGroup 0) (d : Degree) : Finset (DihedralGroup 0) :=
  let limit := d.a + d.b + 1
  (enumerateD limit).filter fun v ↦
    cLength (u * v) = cLength u + cLength v ∧ wordDegree v ≤ d

/-- `adFinset u d` contains precisely the elements of `Ad u d`. -/
@[simp, grind =]
theorem mem_adFinset_iff (u : DihedralGroup 0) (d : Degree) (v : DihedralGroup 0) :
    v ∈ adFinset u d ↔ v ∈ Ad u d := by
  simp only [adFinset, Finset.mem_filter, mem_enumerateD_iff_length_le, cLength_eq_length,
    mem_ad_iff]
  exact ⟨fun ⟨_, hadd, hdeg⟩ ↦ ⟨hadd, hdeg⟩,
    fun h ↦ ⟨Nat.le_of_lt (length_lt_limit_of_mem_Ad h), h.1, h.2⟩⟩

/-- Computable `Finset` realization of the combinatorial curve neighborhood `CurveNeighborhood u d`.
-/
def curveNeighborhoodComputable (u : DihedralGroup 0) (d : Degree) : Finset (DihedralGroup 0) :=
  let A := adFinset u d
  let maxA := A.filter fun w ↦ ∀ w' ∈ A, ¬ (cLength w < cLength w')
  maxA.image fun w ↦ u * w

/-- The finite set `curveNeighborhoodComputable u d` coerces to `CurveNeighborhood u d`. -/
theorem coe_curveNeighborhoodComputable (u : DihedralGroup 0) (d : Degree) :
    (curveNeighborhoodComputable u d : Set (DihedralGroup 0)) = CurveNeighborhood u d := by
  ext v
  rw [main_theorem]
  simp only [curveNeighborhoodComputable, Finset.coe_image, Finset.coe_filter, Set.mem_image,
    mem_adFinset_iff, Set.mem_ofPred_eq, isBruhatMaximalIn_iff_forall_not_length_lt,
    cLength_eq_length]
  constructor
  · rintro ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩
    exact ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩
  · rintro ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩
    exact ⟨w, ⟨hw_ad, hw_max⟩, rfl⟩

private lemma enumerateDList_eq_explicit (n : ℕ) :
    enumerateDList n =
      (List.range (n + 1)).flatMap fun k ↦
        [if k % 2 = 0 then (.r ((k / 2 : ℕ) : ZMod 0) : DihedralGroup 0)
            else .sr ((k / 2 + 1 : ℕ) : ZMod 0),
          if k % 2 = 0 then .r (-((k / 2 : ℕ) : ZMod 0))
            else .sr (-((k / 2 : ℕ) : ZMod 0))] := by
  simp only [enumerateDList, wordProd_alternatingWord_zero_one,
    wordProd_alternatingWord_one_zero, Nat.even_iff]

/-- Concrete computable evaluation: `Γ_{(2, 2)}(1) = {r(2), r(-2)}`. -/
theorem curveNeighborhoodComputable_one_two_two :
    curveNeighborhoodComputable 1 ⟨2, 2⟩ = {.r 2, .r (-2)} := by
  simp only [curveNeighborhoodComputable, adFinset, enumerateD, enumerateDList_eq_explicit]
  decide

/-- Concrete set-level evaluation: `CurveNeighborhood 1 ⟨2, 2⟩ = {r(2), r(-2)}`. -/
theorem curveNeighborhood_one_two_two :
    CurveNeighborhood 1 ⟨2, 2⟩ = {.r 2, .r (-2)} := by
  rw [← coe_curveNeighborhoodComputable, curveNeighborhoodComputable_one_two_two]
  simp

/-- Concrete computable evaluation: `Γ_{(2, 3)}(s₀) = {r(3)}`. -/
theorem curveNeighborhoodComputable_s0_two_three :
    curveNeighborhoodComputable s0 ⟨2, 3⟩ = {.r 3} := by
  simp only [curveNeighborhoodComputable, adFinset, enumerateD, enumerateDList_eq_explicit]
  decide

/-- Concrete set-level evaluation: `CurveNeighborhood s0 ⟨2, 3⟩ = {r(3)}`. -/
theorem curveNeighborhood_s0_two_three :
    CurveNeighborhood s0 ⟨2, 3⟩ = {.r 3} := by
  rw [← coe_curveNeighborhoodComputable, curveNeighborhoodComputable_s0_two_three]
  simp

/-- Counterexample to the code-comment output `{sr(-3)}` for `(s₀, (2, 3))`: `sr(-3)` is not in
`curveNeighborhoodComputable s0 ⟨2, 3⟩`. -/
theorem sr_neg_three_notMem_curveNeighborhoodComputable_s0_two_three :
    DihedralGroup.sr (-3) ∉ curveNeighborhoodComputable s0 ⟨2, 3⟩ := by
  simp only [curveNeighborhoodComputable, adFinset, enumerateD, enumerateDList_eq_explicit]
  decide

/-- Counterexample to the code-comment output `{sr(-3)}` for `(s₀, (2, 3))`: `sr(-3)` is not in
`CurveNeighborhood s0 ⟨2, 3⟩` (its Coxeter length `7` exceeds the maximum reachable length `6`). -/
theorem sr_neg_three_notMem_curveNeighborhood_s0_two_three :
    DihedralGroup.sr (-3) ∉ CurveNeighborhood s0 ⟨2, 3⟩ := by
  rw [← coe_curveNeighborhoodComputable, Finset.mem_coe]
  exact sr_neg_three_notMem_curveNeighborhoodComputable_s0_two_three

/-- Concrete computable evaluation showing `{sr(-3)}` arises at bidegree `(3, 3)`:
`Γ_{(3, 3)}(s₀) = {sr(-3)}`. -/
theorem curveNeighborhoodComputable_s0_three_three :
    curveNeighborhoodComputable s0 ⟨3, 3⟩ = {.sr (-3)} := by
  simp only [curveNeighborhoodComputable, adFinset, enumerateD, enumerateDList_eq_explicit]
  decide

end Papers.arxiv_2604_23211
