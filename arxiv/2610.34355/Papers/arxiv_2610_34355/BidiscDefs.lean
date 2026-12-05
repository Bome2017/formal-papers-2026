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

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import Papers.arxiv_2610_34355.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Symmetrized Bidisc Calculus, Schur Class, and Royal/Flat Geodesics

Coordinate partial derivatives `partialS` and `partialP` on `Complex.symmetrizedBidisc`, the Schur
class `schurClass`, the royal geodesic `royalGeodesic`, and the flat geodesics `flatGeodesic` and
`flatGeodesicZero`, formalizing the definitions and preliminary calculus identities from Section 2
of Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc*
(`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.symmetrization_mem_symmetrizedBidisc`,
  `Papers.arxiv_2610_34355.norm_fst_lt_two_of_mem_symmetrizedBidisc`,
  `Papers.arxiv_2610_34355.norm_snd_lt_one_of_mem_symmetrizedBidisc`: membership and coordinate
  bounds on `Complex.symmetrizedBidisc`.
* `Papers.arxiv_2610_34355.partialS`, `Papers.arxiv_2610_34355.partialP`,
  `Papers.arxiv_2610_34355.domainFDeriv_symmetrizedBidisc_apply`,
  `Papers.arxiv_2610_34355.IsHolomorphicToDisc.isHolomorphicOnDomain_partialS`,
  `Papers.arxiv_2610_34355.IsHolomorphicToDisc.isHolomorphicOnDomain_partialP`,
  `Papers.arxiv_2610_34355.cderiv_comp_symmetrizedBidisc`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_symmetrizedBidisc_iff`: partial derivatives
  $\partial_s G$, $\partial_p G$, chain rules, and Lempert left-inverse characterization on
  $\mathbb{G}_2$.
* `Papers.arxiv_2610_34355.schurClass`, `Papers.arxiv_2610_34355.convex_schurClass`,
  `Papers.arxiv_2610_34355.royalGeodesic`, `Papers.arxiv_2610_34355.flatGeodesic`,
  `Papers.arxiv_2610_34355.flatGeodesicZero`: the Schur class $\mathcal{S}$, the royal geodesic
  $f_r(\lambda) = (2\lambda, \lambda^2)$, and the flat geodesics $f_\beta$ and $f_0$.

## Source correspondence

* Section 2 (`arXiv:2610.34355v1`, lines 100–141): $\mathbb{G}_2$, partial derivatives
  $\partial_s G$ and $\partial_p G$, Schur class $\mathcal{S}$, royal geodesic $f_r$, flat
  geodesics $f_\beta$, and normalized flat geodesic $f_0$.

## Formalization Notes

* In Section 2 (`arXiv:2610.34355v1`, line 135), the prose formula $f_r(\lambda) := (\lambda,
  \lambda^2)$ omits the factor $2$ in the first coordinate; throughout the rest of the paper
  (lines 29–30, 145–183, 240–261) the royal geodesic is $f_r(\lambda) = (2\lambda, \lambda^2)$,
  which is formalized in `Papers.arxiv_2610_34355.royalGeodesic`.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

section SymmetrizedBidiscAPI

/-- For any `z, w : 𝔻`, the symmetrized pair `(z + w, z * w)` lies in
`Complex.symmetrizedBidisc`. -/
theorem symmetrization_mem_symmetrizedBidisc (z w : 𝔻) :
    ((z : ℂ) + (w : ℂ), (z : ℂ) * (w : ℂ)) ∈ symmetrizedBidisc := by
  rw [symmetrizedBidisc_def]
  exact ⟨((z : ℂ), (w : ℂ)), ⟨mem_ball_zero_iff.mpr z.norm_lt_one,
    mem_ball_zero_iff.mpr w.norm_lt_one⟩, symmetrizationMap_apply (z : ℂ) (w : ℂ)⟩

/-- For every point `q = (s, p)` in `Complex.symmetrizedBidisc`, `‖s‖ < 2`. -/
theorem norm_fst_lt_two_of_mem_symmetrizedBidisc {q : ℂ × ℂ} (hq : q ∈ symmetrizedBidisc) :
    ‖q.1‖ < 2 := by
  rw [symmetrizedBidisc_def] at hq
  rcases hq with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [symmetrizationMap_apply]
  simp only [mem_ball_zero_iff] at hz₁ hz₂ ⊢
  exact (norm_add_le z₁ z₂).trans_lt (by linarith)

/-- For every point `q = (s, p)` in `Complex.symmetrizedBidisc`, `‖p‖ < 1`. -/
theorem norm_snd_lt_one_of_mem_symmetrizedBidisc {q : ℂ × ℂ} (hq : q ∈ symmetrizedBidisc) :
    ‖q.2‖ < 1 := by
  rw [symmetrizedBidisc_def] at hq
  rcases hq with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [symmetrizationMap_apply]
  simp only [mem_ball_zero_iff, norm_mul] at hz₁ hz₂ ⊢
  nlinarith [norm_nonneg z₁, norm_nonneg z₂]

/-- First-coordinate complex partial derivative $\partial_s G(q)$ of `G : symmetrizedBidisc → 𝔻`
at `q : symmetrizedBidisc`. -/
noncomputable def partialS (G : symmetrizedBidisc → 𝔻) (q : symmetrizedBidisc) : ℂ :=
  domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ)) q (1, 0)

/-- Definitional unfolding of `partialS`. -/
theorem partialS_def (G : symmetrizedBidisc → 𝔻) (q : symmetrizedBidisc) :
    partialS G q = domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ)) q (1, 0) := by rfl

/-- Second-coordinate complex partial derivative $\partial_p G(q)$ of `G : symmetrizedBidisc → 𝔻`
at `q : symmetrizedBidisc`. -/
noncomputable def partialP (G : symmetrizedBidisc → 𝔻) (q : symmetrizedBidisc) : ℂ :=
  domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ)) q (0, 1)

/-- Definitional unfolding of `partialP`. -/
theorem partialP_def (G : symmetrizedBidisc → 𝔻) (q : symmetrizedBidisc) :
    partialP G q = domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ)) q (0, 1) := by rfl

/-- Expansion of `domainFDeriv (fun r ↦ (G r : ℂ)) q v` on `symmetrizedBidisc` in terms of
`partialS` and `partialP`. -/
theorem domainFDeriv_symmetrizedBidisc_apply (G : symmetrizedBidisc → 𝔻)
    (q : symmetrizedBidisc) (v : ℂ × ℂ) :
    domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ)) q v =
      v.1 * partialS G q + v.2 * partialP G q := by
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialS_def, partialP_def]

/-- Formula expressing `partialS G q` as the slice complex derivative `_root_.deriv (s ↦ g (s, p))`
for any ambient `g : ℂ × ℂ → ℂ` complex-differentiable on `symmetrizedBidisc` agreeing with `G`. -/
theorem partialS_eq_deriv {G : symmetrizedBidisc → 𝔻} {g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g symmetrizedBidisc)
    (hG : ∀ r : symmetrizedBidisc, g (r : ℂ × ℂ) = (G r : ℂ)) (q : symmetrizedBidisc) :
    partialS G q = _root_.deriv (fun s : ℂ ↦ g (s, q.1.2)) q.1.1 := by
  rw [partialS_def, domainFDeriv_eq_fderiv isOpen_symmetrizedBidisc hG q]
  have hd : HasFDerivAt g (fderiv ℂ g (q : ℂ × ℂ)) (q.1.1, q.1.2) := by
    simpa [Prod.mk.eta] using
      (hg.differentiableAt (isOpen_symmetrizedBidisc.mem_nhds q.2)).hasFDerivAt
  have hslice : HasDerivAt (fun s : ℂ ↦ (s, q.1.2)) (1, 0) q.1.1 :=
    (hasDerivAt_id q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)
  exact ((hd.comp_hasDerivAt q.1.1 hslice).deriv).symm

/-- Formula expressing `partialP G q` as the slice complex derivative `_root_.deriv (p ↦ g (s, p))`
for any ambient `g : ℂ × ℂ → ℂ` complex-differentiable on `symmetrizedBidisc` agreeing with `G`. -/
theorem partialP_eq_deriv {G : symmetrizedBidisc → 𝔻} {g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g symmetrizedBidisc)
    (hG : ∀ r : symmetrizedBidisc, g (r : ℂ × ℂ) = (G r : ℂ)) (q : symmetrizedBidisc) :
    partialP G q = _root_.deriv (fun p : ℂ ↦ g (q.1.1, p)) q.1.2 := by
  rw [partialP_def, domainFDeriv_eq_fderiv isOpen_symmetrizedBidisc hG q]
  have hd : HasFDerivAt g (fderiv ℂ g (q : ℂ × ℂ)) (q.1.1, q.1.2) := by
    simpa [Prod.mk.eta] using
      (hg.differentiableAt (isOpen_symmetrizedBidisc.mem_nhds q.2)).hasFDerivAt
  have hslice : HasDerivAt (fun p : ℂ ↦ (q.1.1, p)) (0, 1) q.1.2 :=
    (hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id q.1.2)
  exact ((hd.comp_hasDerivAt q.1.2 hslice).deriv).symm

/-- If `G : symmetrizedBidisc → 𝔻` is holomorphic, then `partialS G` is holomorphic on
`symmetrizedBidisc`. -/
theorem IsHolomorphicToDisc.isHolomorphicOnDomain_partialS {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicToDisc G) : IsHolomorphicOnDomain (partialS G) := by
  rw [isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff] at hG
  rcases hG with ⟨g, hg, hGg⟩
  have hdf : DifferentiableOn ℂ (fderiv ℂ g) symmetrizedBidisc := fun x hx ↦
    ((hg.analyticAt_of_finiteDimensional
      (isOpen_symmetrizedBidisc.mem_nhds hx)).fderiv).differentiableAt.differentiableWithinAt
  rw [isHolomorphicOnDomain_iff]
  refine ⟨fun x ↦ fderiv ℂ g x (1, 0),
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).differentiableOn).comp hdf
      (mapsTo_univ _ _),
    fun q ↦ ?_⟩
  rw [partialS_def, domainFDeriv_eq_fderiv isOpen_symmetrizedBidisc hGg q]

/-- If `G : symmetrizedBidisc → 𝔻` is holomorphic, then `partialP G` is holomorphic on
`symmetrizedBidisc`. -/
theorem IsHolomorphicToDisc.isHolomorphicOnDomain_partialP {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicToDisc G) : IsHolomorphicOnDomain (partialP G) := by
  rw [isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff] at hG
  rcases hG with ⟨g, hg, hGg⟩
  have hdf : DifferentiableOn ℂ (fderiv ℂ g) symmetrizedBidisc := fun x hx ↦
    ((hg.analyticAt_of_finiteDimensional
      (isOpen_symmetrizedBidisc.mem_nhds hx)).fderiv).differentiableAt.differentiableWithinAt
  rw [isHolomorphicOnDomain_iff]
  refine ⟨fun x ↦ fderiv ℂ g x (0, 1),
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).differentiableOn).comp hdf
      (mapsTo_univ _ _),
    fun q ↦ ?_⟩
  rw [partialP_def, domainFDeriv_eq_fderiv isOpen_symmetrizedBidisc hGg q]

/-- Directional chain rule on `symmetrizedBidisc` in terms of `partialS` and `partialP`. -/
theorem cderiv_comp_symmetrizedBidisc {γ : 𝔻 → symmetrizedBidisc} (hγ : IsHolomorphicDisc γ)
    {G : symmetrizedBidisc → 𝔻} (hG : IsHolomorphicToDisc G) (z : 𝔻) :
    Disc.cderiv (fun w : 𝔻 ↦ (G (γ w) : ℂ)) z =
      (Disc.cderiv (fun w : 𝔻 ↦ (γ w : ℂ × ℂ)) z).1 * partialS G (γ z) +
        (Disc.cderiv (fun w : 𝔻 ↦ (γ w : ℂ × ℂ)) z).2 * partialP G (γ z) := by
  have h := cderiv_comp_domain isOpen_symmetrizedBidisc
    (isHolomorphicDisc_iff.mp hγ) (isHolomorphicToDisc_iff.mp hG) z
  rwa [domainFDeriv_symmetrizedBidisc_apply] at h

/-- Coordinate characterization of `IsLempertLeftInverse` on `symmetrizedBidisc` via `partialS` and
`partialP`. -/
theorem isLempertLeftInverse_symmetrizedBidisc_iff {f : 𝔻 → symmetrizedBidisc}
    (hf : IsHolomorphicDisc f) (G : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse f G ↔
      IsHolomorphicLeftInverse f G ∧
        ∀ (z : 𝔻) (q : symmetrizedBidisc),
          G q = z ↔
            (q.1.1 - (f z : ℂ × ℂ).1) * partialS G (f z) +
              (q.1.2 - (f z : ℂ × ℂ).2) * partialP G (f z) = 0 := by
  rw [isLempertLeftInverse_iff_fibre_eq_ker isOpen_symmetrizedBidisc hf G]
  simp only [domainFDeriv_symmetrizedBidisc_apply, Prod.fst_sub, Prod.snd_sub]

/-- The Schur class $\mathcal{S}$ of holomorphic maps `φ : 𝔻 → ℂ` satisfying `‖φ z‖ ≤ 1` for all
`z : 𝔻`. -/
def schurClass : Set (𝔻 → ℂ) := {φ | Disc.IsHolomorphic φ ∧ ∀ z : 𝔻, ‖φ z‖ ≤ 1}

/-- Definitional unfolding of `schurClass`. -/
theorem schurClass_def :
    schurClass = {φ | Disc.IsHolomorphic φ ∧ ∀ z : 𝔻, ‖φ z‖ ≤ 1} := by rfl

@[simp, grind =] theorem mem_schurClass {φ : 𝔻 → ℂ} :
    φ ∈ schurClass ↔ Disc.IsHolomorphic φ ∧ ∀ z : 𝔻, ‖φ z‖ ≤ 1 := by
  rw [schurClass_def]; rfl

/-- The Schur class `schurClass` is convex over `ℝ`. -/
theorem convex_schurClass : Convex ℝ schurClass := by
  intro φ hφ ψ hψ a b ha hb hab
  rw [mem_schurClass] at hφ hψ ⊢
  refine ⟨?_, fun z ↦ ?_⟩
  · have heq : a • φ + b • ψ = fun z ↦ (a : ℂ) • φ z + (b : ℂ) • ψ z := by
      ext z; simp [Complex.real_smul, smul_eq_mul]
    rw [heq]
    exact (hφ.1.const_smul (a : ℂ)).add (hψ.1.const_smul (b : ℂ))
  · calc
      ‖(a • φ + b • ψ) z‖ ≤ ‖a • φ z‖ + ‖b • ψ z‖ := norm_add_le _ _
      _ = a * ‖φ z‖ + b * ‖ψ z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hφ.2 z) ha)
        (mul_le_mul_of_nonneg_left (hψ.2 z) hb)
      _ = 1 := by linarith

/-- Every constant map `𝔻 → ℂ` of norm at most `1` belongs to `schurClass`. -/
theorem const_mem_schurClass {c : ℂ} (hc : ‖c‖ ≤ 1) : (fun _ : 𝔻 ↦ c) ∈ schurClass :=
  mem_schurClass.mpr ⟨Disc.isHolomorphic_const c, fun _ ↦ hc⟩

/-- The coordinate inclusion `z ↦ (z : ℂ)` belongs to `schurClass`. -/
theorem coe_mem_schurClass : (fun z : 𝔻 ↦ (z : ℂ)) ∈ schurClass :=
  mem_schurClass.mpr ⟨Disc.isHolomorphic_coe, fun z ↦ z.norm_lt_one.le⟩

/-- The royal geodesic $f_r : \mathbb{D} \to \mathbb{G}_2$ given by $f_r(z) = (2z, z^2)$. -/
def royalGeodesic (z : 𝔻) : symmetrizedBidisc :=
  ⟨(2 * (z : ℂ), (z : ℂ) ^ 2), by
    simpa only [two_mul, sq] using symmetrization_mem_symmetrizedBidisc z z⟩

/-- Definitional unfolding of `royalGeodesic`. -/
theorem royalGeodesic_def (z : 𝔻) :
    royalGeodesic z =
      ⟨(2 * (z : ℂ), (z : ℂ) ^ 2), by
        simpa only [two_mul, sq] using symmetrization_mem_symmetrizedBidisc z z⟩ := by rfl

@[simp, grind =] theorem coe_royalGeodesic (z : 𝔻) :
    (royalGeodesic z : ℂ × ℂ) = (2 * (z : ℂ), (z : ℂ) ^ 2) := by rfl

/-- The royal geodesic `royalGeodesic` is a holomorphic disc in `symmetrizedBidisc`. -/
theorem isHolomorphicDisc_royalGeodesic : IsHolomorphicDisc royalGeodesic := by
  rw [isHolomorphicDisc_iff, Disc.isHolomorphic_iff]
  exact ⟨fun w : ℂ ↦ (2 * w, w ^ 2), by fun_prop, fun _ ↦ rfl⟩

/-- Complex derivative of `royalGeodesic` at `z : 𝔻`: $f_r'(z) = (2, 2z)$. -/
theorem cderiv_royalGeodesic (z : 𝔻) :
    Disc.cderiv (fun w : 𝔻 ↦ (royalGeodesic w : ℂ × ℂ)) z = (2, 2 * (z : ℂ)) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 (z : ℂ) := by
    simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (z : ℂ)) (z : ℂ) := by
    simpa using hasDerivAt_pow 2 (z : ℂ)
  exact Disc.cderiv_eq_of_hasDerivAt (h1.prodMk h2) fun _ ↦ rfl

/-- Chain-rule identity along `royalGeodesic`: for any holomorphic left inverse `G` of
`royalGeodesic`, $2 \partial_s G(f_r(z)) + 2 z \partial_p G(f_r(z)) = 1$. -/
theorem partialS_royalGeodesic_add_partialP_eq_one {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    2 * partialS G (royalGeodesic z) + 2 * (z : ℂ) * partialP G (royalGeodesic z) = 1 := by
  have h := domainFDeriv_comp_cderiv_eq_one isOpen_symmetrizedBidisc
    isHolomorphicDisc_royalGeodesic hG z
  rwa [cderiv_royalGeodesic, domainFDeriv_symmetrizedBidisc_apply] at h

/-- For any `β, z : 𝔻`, the flat-geodesic point `(β + conj β * z, z)` belongs to
`Complex.symmetrizedBidisc`. -/
theorem flatGeodesic_mem_symmetrizedBidisc (β z : 𝔻) :
    ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ), (z : ℂ)) ∈ symmetrizedBidisc := by
  rw [mem_symmetrizedBidisc_iff]
  have hid : ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ)) -
      starRingEnd ℂ ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ)) * (z : ℂ) =
      (β : ℂ) * ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      show ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ)) -
          (starRingEnd ℂ (β : ℂ) + (β : ℂ) * starRingEnd ℂ (z : ℂ)) * (z : ℂ) =
        (β : ℂ) * (1 - starRingEnd ℂ (z : ℂ) * (z : ℂ)) by ring,
      Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hz_pos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := sub_pos.mpr z.sq_norm_lt_one
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
  nlinarith [β.norm_lt_one]

/-- The flat geodesic $f_\beta : \mathbb{D} \to \mathbb{G}_2$ parameterized by $\beta \in
\mathbb{D}$, given by $f_\beta(z) = (\beta + \overline{\beta} z, z)$. -/
def flatGeodesic (β z : 𝔻) : symmetrizedBidisc :=
  ⟨((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ), (z : ℂ)), flatGeodesic_mem_symmetrizedBidisc β z⟩

/-- Definitional unfolding of `flatGeodesic`. -/
theorem flatGeodesic_def (β z : 𝔻) :
    flatGeodesic β z =
      ⟨((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ), (z : ℂ)),
        flatGeodesic_mem_symmetrizedBidisc β z⟩ := by rfl

@[simp, grind =] theorem coe_flatGeodesic (β z : 𝔻) :
    (flatGeodesic β z : ℂ × ℂ) =
      ((β : ℂ) + starRingEnd ℂ (β : ℂ) * (z : ℂ), (z : ℂ)) := by rfl

/-- For every `β : 𝔻`, `flatGeodesic β` is a holomorphic disc in `symmetrizedBidisc`. -/
theorem isHolomorphicDisc_flatGeodesic (β : 𝔻) : IsHolomorphicDisc (flatGeodesic β) := by
  rw [isHolomorphicDisc_iff, Disc.isHolomorphic_iff]
  exact ⟨fun w : ℂ ↦ ((β : ℂ) + starRingEnd ℂ (β : ℂ) * w, w), by fun_prop, fun _ ↦ rfl⟩

/-- Complex derivative of `flatGeodesic β` at `z : 𝔻`: $f_\beta'(z) = (\overline{\beta}, 1)$. -/
theorem cderiv_flatGeodesic (β z : 𝔻) :
    Disc.cderiv (fun w : 𝔻 ↦ (flatGeodesic β w : ℂ × ℂ)) z =
      (starRingEnd ℂ (β : ℂ), 1) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (β : ℂ) + starRingEnd ℂ (β : ℂ) * w)
      (starRingEnd ℂ (β : ℂ)) (z : ℂ) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (z : ℂ)).const_mul (starRingEnd ℂ (β : ℂ))).const_add (β : ℂ)
  exact Disc.cderiv_eq_of_hasDerivAt (h1.prodMk (hasDerivAt_id (z : ℂ))) fun _ ↦ rfl

/-- Directional derivative of `G ∘ flatGeodesic β` for any holomorphic `G : symmetrizedBidisc → 𝔻`.
-/
theorem cderiv_comp_flatGeodesic {G : symmetrizedBidisc → 𝔻} (hG : IsHolomorphicToDisc G)
    (β z : 𝔻) :
    Disc.cderiv (fun w : 𝔻 ↦ (G (flatGeodesic β w) : ℂ)) z =
      starRingEnd ℂ (β : ℂ) * partialS G (flatGeodesic β z) + partialP G (flatGeodesic β z) := by
  rw [cderiv_comp_symmetrizedBidisc (isHolomorphicDisc_flatGeodesic β) hG z,
    cderiv_flatGeodesic, one_mul]

/-- The normalized flat geodesic $f_0 = f_{\beta = 0} : \mathbb{D} \to \mathbb{G}_2$, given by
$f_0(z) = (0, z)$. -/
noncomputable def flatGeodesicZero : 𝔻 → symmetrizedBidisc := flatGeodesic 0

/-- Definitional unfolding of `flatGeodesicZero`. -/
theorem flatGeodesicZero_def : flatGeodesicZero = flatGeodesic 0 := by rfl

/-- Pointwise relation `flatGeodesicZero z = flatGeodesic 0 z`. -/
theorem flatGeodesicZero_apply (z : 𝔻) : flatGeodesicZero z = flatGeodesic 0 z := by rfl

@[simp, grind =] theorem coe_flatGeodesicZero (z : 𝔻) :
    (flatGeodesicZero z : ℂ × ℂ) = (0, (z : ℂ)) := by simp [flatGeodesicZero_apply]

/-- The normalized flat geodesic `flatGeodesicZero` is a holomorphic disc in `symmetrizedBidisc`. -/
theorem isHolomorphicDisc_flatGeodesicZero : IsHolomorphicDisc flatGeodesicZero := by
  rw [flatGeodesicZero_def]
  exact isHolomorphicDisc_flatGeodesic 0

/-- Complex derivative of `flatGeodesicZero` at `z : 𝔻`: $f_0'(z) = (0, 1)$. -/
theorem cderiv_flatGeodesicZero (z : 𝔻) :
    Disc.cderiv (fun w : 𝔻 ↦ (flatGeodesicZero w : ℂ × ℂ)) z = (0, 1) := by
  simpa [flatGeodesicZero_apply] using cderiv_flatGeodesic 0 z

/-- Chain-rule identity along `flatGeodesicZero`: for any holomorphic left inverse `G` of
`flatGeodesicZero`, $\partial_p G(0, z) = 1$. -/
theorem partialP_flatGeodesicZero_eq_one {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) (z : 𝔻) :
    partialP G (flatGeodesicZero z) = 1 := by
  have h := domainFDeriv_comp_cderiv_eq_one isOpen_symmetrizedBidisc
    isHolomorphicDisc_flatGeodesicZero hG z
  rwa [cderiv_flatGeodesicZero, domainFDeriv_symmetrizedBidisc_apply, zero_mul, one_mul,
    zero_add] at h

end SymmetrizedBidiscAPI

end Papers.arxiv_2610_34355
