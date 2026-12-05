module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34355.BidiscAutomorphism
public import Papers.arxiv_2610_34355.FlatNormalized
public import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Classification and Path Connectedness of Lempert Left Inverses of General Flat Geodesics

Complete classification of Lempert left inverses $K$ of the general flat geodesic
$f_\beta(\lambda) = (\beta + \overline{\beta}\lambda, \lambda)$ for $\beta \in \mathbb{D}$ via
$K = \phi_{a^2}^{-1} \circ G_c \circ T_a$ with $\lvert c \rvert \le 1/2$ and
$\beta = 2a / (1 + \lvert a \rvert^2)$, path connectedness in both the compact-open and pointwise
topologies, the uncoupled-$a$ counterexample, and a non-normalized `β = 4 / 5` witness. Formalizes
Proposition 3.6 and Remark 3.7 of Naveen Gupta, *Lempert left inverses of the Royal and Flat
geodesics of the symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq` and
  `Papers.arxiv_2610_34355.isLempertLeftInverse_flatGeodesic_iff_of_eq` (in
  `Papers.arxiv_2610_34355`): explicit-$a$ classification under
  $\beta = 2a / (1 + \lvert a \rvert^2)$.
* `Papers.arxiv_2610_34355.existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_flatGeodesic_iff`,
  `Papers.arxiv_2610_34355.isComplexGeodesic_flatGeodesic`: unconditional classification via
  `flatGeodesicParam β` and proof that $f_\beta$ is a complex geodesic.
* `Papers.arxiv_2610_34355.not_isHolomorphicLeftInverse_flatGeodesic_of_ne`: counterexample
  for an uncoupled parameter choice $\beta = 0$, $a = 1/2$, $c = 0$.
* `Papers.arxiv_2610_34355.isPathConnected_compactOpen_lempertLeftInverses_flatGeodesic`,
  `Papers.arxiv_2610_34355.isPathConnected_lempertLeftInverses_flatGeodesic`: path
  connectedness of $\mathcal{L}_\beta$ in the compact-open and pointwise topologies.
* `Papers.arxiv_2610_34355.flatGeodesic_four_fifths_witness`: concrete non-normalized
  witness at $\beta = 4/5$, $a = 1/2$.

## Source correspondence

* Proposition 3.6 (`arXiv:2610.34355v1`, lines 392–424):
  `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq`,
  `isLempertLeftInverse_flatGeodesic_iff_of_eq`,
  `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic`,
  `isLempertLeftInverse_flatGeodesic_iff`, `isComplexGeodesic_flatGeodesic`.
* Remark 3.7 (`arXiv:2610.34355v1`, lines 426–430):
  `isPathConnected_compactOpen_lempertLeftInverses_flatGeodesic`,
  `isPathConnected_lempertLeftInverses_flatGeodesic`.

## Formalization Notes

* In Section 3 (`arXiv:2610.34355v1`, lines 389–403), Proposition 3.6 states $K = \phi_{a^2}^{-1}
  \circ G_c \circ T$ without specifying the relation $\beta = 2a / (1 + \lvert a \rvert^2)$
  linking $a \in \mathbb{D}$ to $\beta \in \mathbb{D}$.
  `not_isHolomorphicLeftInverse_flatGeodesic_of_ne` verifies that taking $a = 1/2$ at $\beta = 0$
  fails to produce a left inverse of $f_0$.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Real Set Topology
open scoped Complex.UnitDisc

section GeneralFlatClassification

private lemma isHolomorphicToDisc_comp_unitDiscMoebius (b : 𝔻) {H : symmetrizedBidisc → 𝔻}
    (hH : IsHolomorphicToDisc H) :
    IsHolomorphicToDisc (TauCeti.unitDiscMoebiusEquiv b ∘ H) := by
  rw [isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff] at hH ⊢
  rcases hH with ⟨Φ, hΦd, hΦ⟩
  have hmaps : MapsTo Φ symmetrizedBidisc (ball 0 1) := fun x hx ↦ by
    have heq := hΦ ⟨x, hx⟩
    change Φ x = (H ⟨x, hx⟩ : ℂ) at heq
    rw [heq, mem_ball_zero_iff]
    exact (H ⟨x, hx⟩).norm_lt_one
  refine ⟨(fun w ↦ (w - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * w)) ∘ Φ,
    (TauCeti.differentiableOn_unitDiscMoebiusFormula b).comp hΦd hmaps, fun q ↦ ?_⟩
  simp only [Function.comp_apply, TauCeti.unitDiscMoebiusEquiv_apply, TauCeti.coe_unitDiscMoebius,
    hΦ q]

private lemma isHolomorphicToDisc_comp_symmetrizedBidiscAut (a : 𝔻) {H : symmetrizedBidisc → 𝔻}
    (hH : IsHolomorphicToDisc H) :
    IsHolomorphicToDisc (H ∘ symmetrizedBidiscAut a) := by
  rw [isHolomorphicToDisc_iff] at hH ⊢
  exact hH.comp (isHolomorphicOnDomain_symmetrizedBidiscAut a)

private lemma exists_hyperplane_fibre_of_comp_aut (b : 𝔻) (ψ : 𝔻 ≃ 𝔻)
    {G₁ G₂ : symmetrizedBidisc → 𝔻} (hG : ∀ q, G₂ q = ψ (G₁ (symmetrizedBidiscAut b q)))
    (hfib₁ : ∀ w : 𝔻, ∃ H : Set (ℂ × ℂ),
      IsComplexHyperplane H ∧ Subtype.val '' (G₁ ⁻¹' {w}) = symmetrizedBidisc ∩ H)
    (hne₂ : ∀ z : 𝔻, ∃ q₀ : symmetrizedBidisc, G₂ q₀ = z) (z : 𝔻) :
    ∃ H' : Set (ℂ × ℂ), IsComplexHyperplane H' ∧
      Subtype.val '' (G₂ ⁻¹' {z}) = symmetrizedBidisc ∩ H' := by
  rcases hfib₁ (ψ.symm z) with ⟨H, hH, hfib⟩
  have hH_mem : ∀ r : symmetrizedBidisc, (r : ℂ × ℂ) ∈ H ↔ G₁ r = ψ.symm z := fun r ↦ by
    have hmem : (r : ℂ × ℂ) ∈ Subtype.val '' (G₁ ⁻¹' {ψ.symm z}) ↔
        (r : ℂ × ℂ) ∈ symmetrizedBidisc ∩ H := by rw [hfib]
    simpa [r.2] using hmem.symm
  obtain ⟨q₀, hq₀⟩ := hne₂ z
  have hne : ∃ q : symmetrizedBidisc, (symmetrizedBidiscAut b q : ℂ × ℂ) ∈ H :=
    ⟨q₀, (hH_mem _).mpr (ψ.injective (by simpa [hG q₀] using hq₀))⟩
  obtain ⟨H', hH', hH'_iff⟩ := exists_isComplexHyperplane_preimage_symmetrizedBidiscAut b hH hne
  refine ⟨H', hH', Set.ext fun x ↦ ?_⟩
  constructor
  · rintro ⟨q, hqz, rfl⟩
    exact ⟨q.2, (hH'_iff q).mp ((hH_mem _).mpr (ψ.injective (by simpa [hG q] using hqz)))⟩
  · rintro ⟨hx, hxH'⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change G₂ ⟨x, hx⟩ = z
    rw [hG ⟨x, hx⟩, (hH_mem _).mp ((hH'_iff ⟨x, hx⟩).mpr hxH'), ψ.apply_symm_apply]

private lemma isLempertLeftInverse_flatGeodesic_iff_aux {β a : 𝔻}
    (hβ : (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2)) (K : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse (flatGeodesic β) K ↔
      IsLempertLeftInverse flatGeodesicZero
        (TauCeti.unitDiscMoebiusEquiv (a * a) ∘ K ∘ (symmetrizedBidiscAut a).symm) := by
  let φ := TauCeti.unitDiscMoebiusEquiv (a * a)
  let T := symmetrizedBidiscAut a
  let L : symmetrizedBidisc → 𝔻 := φ ∘ K ∘ T.symm
  constructor
  · intro hK
    have hK_left := hK.left_inv
    have hL_hol : IsHolomorphicToDisc L :=
      isHolomorphicToDisc_comp_unitDiscMoebius (a * a) (by
        simpa [T] using isHolomorphicToDisc_comp_symmetrizedBidiscAut (-a) hK.isHolomorphicToDisc)
    have hL_inv : ∀ w : 𝔻, L (flatGeodesicZero w) = w := fun w ↦ by
      have hT : T.symm (flatGeodesicZero w) = flatGeodesic β (φ.symm w) := by
        apply T.injective
        rw [T.apply_symm_apply, symmetrizedBidiscAut_flatGeodesic hβ (φ.symm w)]
        exact congrArg flatGeodesicZero (φ.apply_symm_apply w).symm
      change φ (K (T.symm (flatGeodesicZero w))) = w
      rw [hT, hK_left (φ.symm w), φ.apply_symm_apply]
    rw [isLempertLeftInverse_iff] at hK
    refine isLempertLeftInverse_iff.mpr ⟨isHolomorphicLeftInverse_iff.mpr ⟨hL_hol, hL_inv⟩,
      exists_hyperplane_fibre_of_comp_aut (-a) φ
        (fun _ ↦ by rw [symmetrizedBidiscAut_symm]; rfl) hK.2
        fun w ↦ ⟨flatGeodesicZero w, hL_inv w⟩⟩
  · intro hL
    have hL_left := hL.left_inv
    have hK_eq : K = TauCeti.unitDiscMoebiusEquiv (-(a * a)) ∘ L ∘ T := by
      funext q
      rw [← TauCeti.unitDiscMoebiusEquiv_symm]
      change K q = φ.symm (φ (K (T.symm (T q))))
      rw [T.symm_apply_apply, φ.symm_apply_apply]
    have hK_hol : IsHolomorphicToDisc K := by
      rw [hK_eq]
      exact isHolomorphicToDisc_comp_unitDiscMoebius (-(a * a))
        (isHolomorphicToDisc_comp_symmetrizedBidiscAut a hL.isHolomorphicToDisc)
    have hK_inv : ∀ z : 𝔻, K (flatGeodesic β z) = z := fun z ↦ by
      have h1 : L (T (flatGeodesic β z)) = φ z := by
        change L (symmetrizedBidiscAut a (flatGeodesic β z)) = φ z
        rw [symmetrizedBidiscAut_flatGeodesic hβ z]
        exact hL_left (φ z)
      change φ (K (T.symm (T (flatGeodesic β z)))) = φ z at h1
      rw [T.symm_apply_apply] at h1
      exact φ.injective h1
    rw [isLempertLeftInverse_iff] at hL
    refine isLempertLeftInverse_iff.mpr ⟨isHolomorphicLeftInverse_iff.mpr ⟨hK_hol, hK_inv⟩,
      exists_hyperplane_fibre_of_comp_aut a φ.symm (fun q ↦ by
        change K q = φ.symm (φ (K (T.symm (T q))))
        rw [T.symm_apply_apply, φ.symm_apply_apply]) hL.2
        fun z ↦ ⟨flatGeodesic β z, hK_inv z⟩⟩

/-- Uniqueness and existence for `flatGeodesic β` (explicit `a`): if
`β = 2a / (1 + ‖a‖^2)`, then every Lempert left inverse `K` of `flatGeodesic β` is uniquely
of the form `(φ_{a^2})⁻¹ ∘ flatLeftInverse c ∘ T_a` with `‖c‖ ≤ 1 / 2`. -/
theorem existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq {β a : 𝔻}
    (hβ : (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2)) {K : symmetrizedBidisc → 𝔻}
    (hK : IsLempertLeftInverse (flatGeodesic β) K) :
    ∃! c : ℂ, ‖c‖ ≤ 1 / 2 ∧
      K = (TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse c ∘
        symmetrizedBidiscAut a := by
  let φ := TauCeti.unitDiscMoebiusEquiv (a * a)
  let T := symmetrizedBidiscAut a
  let L : symmetrizedBidisc → 𝔻 := φ ∘ K ∘ T.symm
  have hL : IsLempertLeftInverse flatGeodesicZero L :=
    (isLempertLeftInverse_flatGeodesic_iff_aux hβ K).mp hK
  obtain ⟨c, ⟨hc, hLc⟩, huniq⟩ :=
    existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero hL
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · ext1 q
    change K q = φ.symm (flatLeftInverse c (T q))
    rw [← hLc]
    change K q = φ.symm (φ (K (T.symm (T q))))
    rw [T.symm_apply_apply, φ.symm_apply_apply]
  · rintro c' ⟨hc', hKc'⟩
    refine huniq c' ⟨hc', ?_⟩
    ext1 q
    have hq := congrArg φ (congrFun hKc' (T.symm q))
    change φ (K (T.symm q)) = φ (φ.symm (flatLeftInverse c' (T (T.symm q)))) at hq
    rwa [T.apply_symm_apply, φ.apply_symm_apply] at hq

/-- Characterization of Lempert left inverses of `flatGeodesic β` (explicit `a`): if
`β = 2a / (1 + ‖a‖^2)`, then `K : symmetrizedBidisc → 𝔻` is a Lempert left inverse of
`flatGeodesic β` if and only if `K = (φ_{a^2})⁻¹ ∘ flatLeftInverse c ∘ T_a` for some `c : ℂ`
with `‖c‖ ≤ 1 / 2`. -/
theorem isLempertLeftInverse_flatGeodesic_iff_of_eq {β a : 𝔻}
    (hβ : (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2)) (K : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse (flatGeodesic β) K ↔
      ∃ c : ℂ, ‖c‖ ≤ 1 / 2 ∧
        K = (TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse c ∘
          symmetrizedBidiscAut a := by
  constructor
  · intro hK
    exact (existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq hβ hK).exists
  · rintro ⟨c, hc, hK⟩
    rw [isLempertLeftInverse_flatGeodesic_iff_aux hβ K]
    have hL : (TauCeti.unitDiscMoebiusEquiv (a * a) ∘ K ∘ (symmetrizedBidiscAut a).symm) =
        flatLeftInverse c := by
      ext1 q
      have hq := congrFun hK ((symmetrizedBidiscAut a).symm q)
      change K ((symmetrizedBidiscAut a).symm q) =
        (TauCeti.unitDiscMoebiusEquiv (a * a)).symm
          (flatLeftInverse c ((symmetrizedBidiscAut a) ((symmetrizedBidiscAut a).symm q))) at hq
      rw [Equiv.apply_symm_apply] at hq
      change TauCeti.unitDiscMoebiusEquiv (a * a) (K ((symmetrizedBidiscAut a).symm q)) =
        flatLeftInverse c q
      rw [hq, Equiv.apply_symm_apply]
    rw [hL]
    exact isLempertLeftInverse_flatLeftInverse hc

/-- Uniqueness and existence for `flatGeodesic β`: for any `β : 𝔻`, every Lempert left
inverse `K` of `flatGeodesic β` corresponds to a unique `c : ℂ` with `‖c‖ ≤ 1 / 2` using
`a = flatGeodesicParam β`. -/
theorem existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic {β : 𝔻}
    {K : symmetrizedBidisc → 𝔻} (hK : IsLempertLeftInverse (flatGeodesic β) K) :
    ∃! c : ℂ, ‖c‖ ≤ 1 / 2 ∧
      K = (TauCeti.unitDiscMoebiusEquiv (flatGeodesicParam β * flatGeodesicParam β)).symm ∘
        flatLeftInverse c ∘ symmetrizedBidiscAut (flatGeodesicParam β) :=
  existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq
    (flatGeodesicParam_spec β) hK

/-- Characterization of Lempert left inverses of `flatGeodesic β`: for any `β : 𝔻`,
`K : symmetrizedBidisc → 𝔻` is a Lempert left inverse of `flatGeodesic β` if and only if
`K = (φ_{a^2})⁻¹ ∘ flatLeftInverse c ∘ T_a` for some `c : ℂ` with `‖c‖ ≤ 1 / 2`, where
`a = flatGeodesicParam β`. -/
theorem isLempertLeftInverse_flatGeodesic_iff (β : 𝔻) (K : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse (flatGeodesic β) K ↔
      ∃ c : ℂ, ‖c‖ ≤ 1 / 2 ∧
        K = (TauCeti.unitDiscMoebiusEquiv (flatGeodesicParam β * flatGeodesicParam β)).symm ∘
          flatLeftInverse c ∘ symmetrizedBidiscAut (flatGeodesicParam β) :=
  isLempertLeftInverse_flatGeodesic_iff_of_eq (flatGeodesicParam_spec β) K

/-- Every flat geodesic `flatGeodesic β` (`β : 𝔻`) is a complex geodesic of `symmetrizedBidisc`. -/
theorem isComplexGeodesic_flatGeodesic (β : 𝔻) : IsComplexGeodesic (flatGeodesic β) := by
  let a := flatGeodesicParam β
  let K := (TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse 0 ∘ symmetrizedBidiscAut a
  have hK : IsLempertLeftInverse (flatGeodesic β) K :=
    (isLempertLeftInverse_flatGeodesic_iff β K).mpr ⟨0, by norm_num, rfl⟩
  exact isComplexGeodesic_iff.mpr
    ⟨isHolomorphicDisc_flatGeodesic β, K, hK.isHolomorphicLeftInverse⟩

/-- Counterexample for an uncoupled automorphism parameter: when `β = 0`, `a = 1 / 2`, and
`c = 0`, the map `φ_{a^2}⁻¹ ∘ G_0 ∘ T_a` fails to be a holomorphic left inverse of
`flatGeodesic 0` (at `z = 0`, it evaluates to `8 / 17 ≠ 0`). -/
theorem not_isHolomorphicLeftInverse_flatGeodesic_of_ne :
    let a : 𝔻 := UnitDisc.mk (1 / 2) (by norm_num)
    ¬ IsHolomorphicLeftInverse (flatGeodesic 0)
        ((TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse 0 ∘
          symmetrizedBidiscAut a) := by
  intro a hinv
  have h0 := congrArg (fun u : 𝔻 ↦ (u : ℂ)) (hinv.left_inv 0)
  have ha : (a : ℂ) = 1 / 2 := UnitDisc.coe_mk _ _
  have hT0 : (symmetrizedBidiscAut a (flatGeodesic 0 0) : ℂ × ℂ) = (-1, 1 / 4) := by
    rw [coe_symmetrizedBidiscAut, coe_flatGeodesic]
    simp only [UnitDisc.coe_zero, map_zero, add_zero, mul_zero, sub_zero, div_one,
      zero_sub, zero_add, ha]
    norm_num
  have hG0 : (flatLeftInverse 0 (symmetrizedBidiscAut a (flatGeodesic 0 0)) : ℂ) = 1 / 4 := by
    rw [coe_flatLeftInverse (by norm_num), congrArg Prod.fst hT0, congrArg Prod.snd hT0]
    norm_num
  simp only [Function.comp_apply, TauCeti.unitDiscMoebiusEquiv_symm,
    TauCeti.unitDiscMoebiusEquiv_apply, TauCeti.coe_unitDiscMoebius, UnitDisc.coe_neg,
    UnitDisc.coe_mul, UnitDisc.coe_zero, map_neg, map_mul, hG0, ha] at h0
  norm_num [map_div₀, map_ofNat] at h0

/-- Path-connectedness for `flatGeodesic β` (compact-open topology): for every `β : 𝔻`,
the collection of all Lempert left inverses of `flatGeodesic β` in `C(symmetrizedBidisc, 𝔻)` is
path-connected. -/
theorem isPathConnected_compactOpen_lempertLeftInverses_flatGeodesic (β : 𝔻) :
    IsPathConnected (lempertLeftInversesContinuous (flatGeodesic β)) := by
  let a := flatGeodesicParam β
  let φ := TauCeti.unitDiscMoebiusEquiv (a * a)
  let T := symmetrizedBidiscAut a
  let Φ : closedBall (0 : ℂ) (1 / 2) → C(symmetrizedBidisc, 𝔻) := fun c ↦
    ⟨φ.symm ∘ flatLeftInverse (c : ℂ) ∘ T, by
      have hK : IsLempertLeftInverse (flatGeodesic β) (φ.symm ∘ flatLeftInverse (c : ℂ) ∘ T) :=
        (isLempertLeftInverse_flatGeodesic_iff β _).mpr
          ⟨(c : ℂ), mem_closedBall_zero_iff.mp c.2, rfl⟩
      exact hK.isHolomorphicLeftInverse.continuous⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    rw [UnitDisc.isEmbedding_coe.continuous_iff]
    change Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
      ((Φ x.1 x.2 : 𝔻) : ℂ)
    have hM_cont : Continuous fun u : 𝔻 ↦ (φ.symm u : ℂ) :=
      (UnitDisc.continuous_coe.comp (TauCeti.continuous_unitDiscMoebius (-(a * a)))).congr
        fun u ↦ by simp [φ]
    have hG_cont : Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
        flatLeftInverse (x.1 : ℂ) (T x.2) := by
      rw [UnitDisc.isEmbedding_coe.continuous_iff]
      change Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
        ((flatLeftInverse (x.1 : ℂ) (T x.2) : 𝔻) : ℂ)
      have heq : (fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
          ((flatLeftInverse (x.1 : ℂ) (T x.2) : 𝔻) : ℂ)) =
          fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
            ((T x.2).1.2 + (x.1 : ℂ) * (T x.2).1.1) /
              (1 + starRingEnd ℂ (x.1 : ℂ) * (T x.2).1.1) := by
        ext ⟨c, q⟩; exact coe_flatLeftInverse (mem_closedBall_zero_iff.mp c.2) (T q)
      rw [heq]
      have hT_cont : Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
          (T x.2 : ℂ × ℂ) :=
        continuous_subtype_val.comp ((continuous_symmetrizedBidiscAut a).comp continuous_snd)
      have hT1 := continuous_fst.comp hT_cont
      have hT2 := continuous_snd.comp hT_cont
      refine Continuous.div (hT2.add ((continuous_subtype_val.comp continuous_fst).mul hT1))
        (continuous_const.add
          ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).mul hT1))
        fun ⟨c, q⟩ ↦ one_add_conj_mul_fst_ne_zero (mem_closedBall_zero_iff.mp c.2) (T q)
    exact hM_cont.comp hG_cont
  have hpc : PathConnectedSpace (closedBall (0 : ℂ) (1 / 2)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ℂ) (1 / 2)).isPathConnected (nonempty_closedBall.mpr (by norm_num)))
  have hrange : range Φ = lempertLeftInversesContinuous (flatGeodesic β) := by
    ext K
    rw [mem_range, mem_lempertLeftInversesContinuous, isLempertLeftInverse_flatGeodesic_iff]
    refine ⟨fun ⟨c, hEq⟩ ↦ ⟨(c : ℂ), mem_closedBall_zero_iff.mp c.2, hEq ▸ rfl⟩, ?_⟩
    rintro ⟨c, hc, hEq⟩
    exact ⟨⟨c, mem_closedBall_zero_iff.mpr hc⟩, ContinuousMap.ext fun q ↦ (congrFun hEq q).symm⟩
  rw [← hrange]
  exact isPathConnected_range hΦ_cont

/-- Path-connectedness for `flatGeodesic β` (pointwise topology): for every `β : 𝔻`, the
collection `lempertLeftInverses (flatGeodesic β)` is path-connected. -/
theorem isPathConnected_lempertLeftInverses_flatGeodesic (β : 𝔻) :
    IsPathConnected (lempertLeftInverses (flatGeodesic β)) :=
  isPathConnected_lempertLeftInverses_of_compactOpen
    (isPathConnected_compactOpen_lempertLeftInverses_flatGeodesic β)

/-- Concrete non-normalized witness (`β = 4 / 5`, `a = 1 / 2`, `c = 0` and `c = 1 / 2`):
verifies `(4 / 5 : ℂ) = 2 * (1 / 2) / (1 + ‖1 / 2‖^2)` and exhibits two distinct Lempert left
inverses of `flatGeodesic ⟨4 / 5, ...⟩`. -/
theorem flatGeodesic_four_fifths_witness :
    let β : 𝔻 := UnitDisc.mk (4 / 5) (by norm_num)
    let a : 𝔻 := UnitDisc.mk (1 / 2) (by norm_num)
    let K₀ : symmetrizedBidisc → 𝔻 :=
      (TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse 0 ∘ symmetrizedBidiscAut a
    let K₁ : symmetrizedBidisc → 𝔻 :=
      (TauCeti.unitDiscMoebiusEquiv (a * a)).symm ∘ flatLeftInverse (1 / 2) ∘
        symmetrizedBidiscAut a
    (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2) ∧
      IsLempertLeftInverse (flatGeodesic β) K₀ ∧
      IsLempertLeftInverse (flatGeodesic β) K₁ ∧
      K₀ ≠ K₁ := by
  intro β a K₀ K₁
  have hβ : (β : ℂ) = 2 * (a : ℂ) / (1 + ‖(a : ℂ)‖ ^ 2) := by
    simp only [β, a, UnitDisc.coe_mk]; norm_num
  refine ⟨hβ, (isLempertLeftInverse_flatGeodesic_iff_of_eq hβ K₀).mpr ⟨0, by norm_num, rfl⟩,
    (isLempertLeftInverse_flatGeodesic_iff_of_eq hβ K₁).mpr ⟨1 / 2, by norm_num, rfl⟩,
    fun hEq ↦ ?_⟩
  have hr : ((1 / 2 : ℂ), (0 : ℂ)) ∈ symmetrizedBidisc := by
    rw [mem_symmetrizedBidisc_iff]; norm_num
  let q : symmetrizedBidisc := (symmetrizedBidiscAut a).symm ⟨(1 / 2, 0), hr⟩
  have hq : symmetrizedBidiscAut a q = ⟨(1 / 2, 0), hr⟩ :=
    (symmetrizedBidiscAut a).apply_symm_apply _
  have hval := congrFun hEq q
  change (TauCeti.unitDiscMoebiusEquiv (a * a)).symm
      (flatLeftInverse 0 (symmetrizedBidiscAut a q)) =
    (TauCeti.unitDiscMoebiusEquiv (a * a)).symm
      (flatLeftInverse (1 / 2) (symmetrizedBidiscAut a q)) at hval
  rw [hq] at hval
  have hcoe := congrArg (fun u : 𝔻 ↦ (u : ℂ))
    ((TauCeti.unitDiscMoebiusEquiv (a * a)).symm.injective hval)
  rw [coe_flatLeftInverse (by norm_num), coe_flatLeftInverse (by norm_num)] at hcoe
  norm_num [map_div₀, map_ofNat] at hcoe

end GeneralFlatClassification

end Papers.arxiv_2610_34355
