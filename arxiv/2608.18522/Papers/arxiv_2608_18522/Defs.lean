module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PathEntry.Basic

/-!
# Core Physical Channel, Dictionary, and Evidence-Map Definitions

Foundational definitions for the narrowband geometric wireless channel model, direction grids,
matched-filter dictionary atoms, Frobenius normalization, and 1D matched-filter footprints
from `arXiv:2608.18522v1`. General carrier structures and operations are imported from
`PaperLib.LinearAlgebra.Matrix.PathEntry.Basic`.

## Main declarations

- `steeringVector`, `steeringVectorDeriv`, `dirichletKernel`: centered uniform linear array
  (ULA) steering vectors, spatial coordinate derivatives, and the normalized Dirichlet kernel.
- `pathAtom`, `multipathChannel`, `effectiveAngle`, `PathEntry`, `realPayloadSize`,
  `reconstructChannel`: rank-1 spatial steering atoms, $K$-path MIMO channels, effective
  spatial angles $\psi = \arcsin(u)$, $4K$-parameter path entries, and analytical base-station
  channel reconstruction.
- `DirectionGrid`, `uniformDirectionGrid`, `asuReferenceGrid`, `dictAtom`, `dictAtomDerivR`,
  `dictAtomDerivT`: receive/transmit direction grids, the reference $28 \times 28$ ASU grid over
  $[-\sin(75^\circ), \sin(75^\circ)]$, dictionary atoms, and spatial derivative dictionaries.
- `frobeniusInner`, `frobeniusNormSq`, `channelScale`, `normalizedChannel`, `evidenceMap`,
  `receiveFootprint`, `transmitFootprint`, `footprintMatrixR`, `footprintMatrixT`: Frobenius inner
  product and norm, channel normalization, matched-filter evidence map, and 1D path footprints.

## Source correspondence

Formalizes the core definitions of `arXiv:2608.18522v1`:

- `Sections/Background.tex` (`\label{eq:steering-vector}`, lines 36–98): `steeringVector`,
  `effectiveAngle`, `pathAtom`, `multipathChannel`, `PathEntry`, `realPayloadSize`,
  `reconstructChannel`.
- `Sections/Methodology.tex` (`\label{eq:grid-dictionary}`,
  lines 43–78): `DirectionGrid`, `uniformDirectionGrid`, `dictAtom`, `evidenceMap`.
- `Sections/Appendix_B.tex` (`\label{eq:app_br}`, lines 7–64, 512–564): `frobeniusInner`,
  `frobeniusNormSq`, `receiveFootprint`, `transmitFootprint`, `dirichletKernel`,
  `footprintMatrixR`, `footprintMatrixT`, `asuReferenceGrid`, `channelScale`,
  `normalizedChannel`, `steeringVectorDeriv`, `dictAtomDerivR`, `dictAtomDerivT`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_18522

/-! ### 1. Centered ULA Steering Vectors and Normalized Dirichlet Kernel -/

/-- Centered uniform linear array (ULA) steering vector `a_N(u)` evaluated at spatial coordinate
`u ∈ [-1, 1]`, with entries `N⁻¹/² exp(j π (n - (N - 1)/2) u)`. -/
noncomputable abbrev steeringVector (N : ℕ) (u : ℝ) : Fin N → ℂ :=
  PaperLib.Matrix.steeringVector N u

/-- Definitional equation for `steeringVector`. -/
theorem steeringVector_def (N : ℕ) (u : ℝ) :
    steeringVector N u =
      fun (n : Fin N) ↦
        ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u) :=
  funext (PaperLib.Matrix.steeringVector_apply N u)

@[grind =]
theorem steeringVector_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    steeringVector N u n =
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u) :=
  PaperLib.Matrix.steeringVector_apply N u n

/-- Spatial derivative `a'_N(u)` of the centered ULA steering vector with respect to the
spatial coordinate `u`. -/
noncomputable abbrev steeringVectorDeriv (N : ℕ) (u : ℝ) : Fin N → ℂ :=
  PaperLib.Matrix.steeringVectorDeriv N u

/-- Definitional equation for `steeringVectorDeriv`. -/
theorem steeringVectorDeriv_def (N : ℕ) (u : ℝ) :
    steeringVectorDeriv N u =
      fun (n : Fin N) ↦
        Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * steeringVector N u n :=
  funext (PaperLib.Matrix.steeringVectorDeriv_apply N u)

@[grind =]
theorem steeringVectorDeriv_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    steeringVectorDeriv N u n =
      Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * steeringVector N u n :=
  PaperLib.Matrix.steeringVectorDeriv_apply N u n

/-- Normalized Dirichlet kernel `κ_N(δ) = sin(N π δ / 2) / (N sin(π δ / 2))`, extended by
continuity to `cos((N - 1) π δ / 2)` at zeros of `sin(π δ / 2)`. -/
noncomputable abbrev dirichletKernel (N : ℕ) (δ : ℝ) : ℝ :=
  PaperLib.Matrix.dirichletKernel N δ

/-- Definitional equation for `dirichletKernel`. -/
theorem dirichletKernel_def (N : ℕ) (δ : ℝ) :
    dirichletKernel N δ =
      if Real.sin (Real.pi * δ / 2) = 0 then
        Real.cos (((N : ℝ) - 1) * Real.pi * δ / 2)
      else
        Real.sin ((N : ℝ) * Real.pi * δ / 2) / ((N : ℝ) * Real.sin (Real.pi * δ / 2)) := by
  by_cases h : Real.sin (Real.pi * δ / 2) = 0
  · simp only [h, ↓reduceIte]
    exact PaperLib.Matrix.dirichletKernel_of_sin_eq_zero h
  · simp only [h, ↓reduceIte]
    exact PaperLib.Matrix.dirichletKernel_of_sin_ne_zero h

/-- Evaluation of `dirichletKernel` at removable singularities where `sin(π δ / 2) = 0`. -/
theorem dirichletKernel_of_sin_eq_zero {N : ℕ} {δ : ℝ}
    (h : Real.sin (Real.pi * δ / 2) = 0) :
    dirichletKernel N δ = Real.cos (((N : ℝ) - 1) * Real.pi * δ / 2) :=
  PaperLib.Matrix.dirichletKernel_of_sin_eq_zero h

/-- Evaluation of `dirichletKernel` away from zeros of `sin(π δ / 2)`. -/
theorem dirichletKernel_of_sin_ne_zero {N : ℕ} {δ : ℝ}
    (h : Real.sin (Real.pi * δ / 2) ≠ 0) :
    dirichletKernel N δ =
      Real.sin ((N : ℝ) * Real.pi * δ / 2) / ((N : ℝ) * Real.sin (Real.pi * δ / 2)) :=
  PaperLib.Matrix.dirichletKernel_of_sin_ne_zero h

/-! ### 2. Geometric Multipath Channel and Analytical Reconstruction -/

/-- Unit-gain rank-1 spatial steering atom `a_{N_r}(u_r) a_{N_t}(u_t)^H`. -/
noncomputable abbrev pathAtom (N_r N_t : ℕ) (u_r u_t : ℝ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.pathAtom N_r N_t u_r u_t

/-- Definitional equation for `pathAtom`. -/
theorem pathAtom_def (N_r N_t : ℕ) (u_r u_t : ℝ) :
    pathAtom N_r N_t u_r u_t =
      Matrix.vecMulVec (steeringVector N_r u_r) (star (steeringVector N_t u_t)) := by
  ext i j
  exact PaperLib.Matrix.pathAtom_apply N_r N_t u_r u_t i j

@[grind =]
theorem pathAtom_apply (N_r N_t : ℕ) (u_r u_t : ℝ) (i : Fin N_r) (j : Fin N_t) :
    pathAtom N_r N_t u_r u_t i j =
      steeringVector N_r u_r i * star (steeringVector N_t u_t j) :=
  PaperLib.Matrix.pathAtom_apply N_r N_t u_r u_t i j

/-- Narrowband geometric multipath MIMO channel matrix
`H = ∑ k, g_k a_{N_r}(u_{r,k}) a_{N_t}(u_{t,k})^H`. -/
noncomputable abbrev multipathChannel (N_r N_t K : ℕ) (g : Fin K → ℂ)
    (u_r u_t : Fin K → ℝ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.multipathChannel N_r N_t K g u_r u_t

/-- Definitional equation for `multipathChannel`. -/
theorem multipathChannel_def (N_r N_t K : ℕ) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    multipathChannel N_r N_t K g u_r u_t =
      ∑ k : Fin K, g k • pathAtom N_r N_t (u_r k) (u_t k) := by
  ext i j
  refine (PaperLib.Matrix.multipathChannel_apply N_r N_t K g u_r u_t i j).trans ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.pathAtom_apply,
    mul_assoc]

@[grind =]
theorem multipathChannel_apply (N_r N_t K : ℕ) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (i : Fin N_r) (j : Fin N_t) :
    multipathChannel N_r N_t K g u_r u_t i j =
      ∑ k : Fin K,
        g k * steeringVector N_r (u_r k) i * star (steeringVector N_t (u_t k) j) :=
  PaperLib.Matrix.multipathChannel_apply N_r N_t K g u_r u_t i j

/-- Effective spatial angle `ψ = arcsin(u)` reported for a spatial coordinate `u`. -/
noncomputable abbrev effectiveAngle (u : ℝ) : ℝ :=
  PaperLib.Matrix.effectiveAngle u

/-- Definitional equation for `effectiveAngle`. -/
theorem effectiveAngle_def (u : ℝ) : effectiveAngle u = Real.arcsin u :=
  PaperLib.Matrix.effectiveAngle_eq_arcsin u

@[grind =]
theorem effectiveAngle_apply (u : ℝ) : effectiveAngle u = Real.arcsin u :=
  PaperLib.Matrix.effectiveAngle_eq_arcsin u

/-- Transmitted four-scalar representation `(Re g, Im g, ψ_r, ψ_t)` of a single retained
propagation path. -/
abbrev PathEntry : Type :=
  PaperLib.Matrix.PathEntry

/-- Complex path gain `g = gainRe + j gainIm` recovered from a `PathEntry`. -/
abbrev PathEntry.gain (e : PathEntry) : ℂ :=
  PaperLib.Matrix.PathEntry.gain e

/-- Definitional equation for `PathEntry.gain`. -/
theorem PathEntry.gain_def (e : PathEntry) : e.gain = ⟨e.gainRe, e.gainIm⟩ :=
  Complex.ext (PaperLib.Matrix.PathEntry.gain_re e) (PaperLib.Matrix.PathEntry.gain_im e)

@[grind =]
theorem PathEntry.gain_re (e : PathEntry) : e.gain.re = e.gainRe :=
  PaperLib.Matrix.PathEntry.gain_re e

@[grind =]
theorem PathEntry.gain_im (e : PathEntry) : e.gain.im = e.gainIm :=
  PaperLib.Matrix.PathEntry.gain_im e

/-- Complex decomposition `e.gain = gainRe + gainIm * j`. -/
theorem PathEntry.gain_eq_add (e : PathEntry) :
    e.gain = (e.gainRe : ℂ) + (e.gainIm : ℂ) * Complex.I :=
  PaperLib.Matrix.PathEntry.gain_eq_add e

/-- Receive spatial coordinate `u_r = sin(ψ_r)` recovered at the base station. -/
noncomputable abbrev PathEntry.rxCoord (e : PathEntry) : ℝ :=
  PaperLib.Matrix.PathEntry.rxCoord e

/-- Definitional equation for `PathEntry.rxCoord`. -/
theorem PathEntry.rxCoord_def (e : PathEntry) : e.rxCoord = Real.sin e.rxAngle :=
  PaperLib.Matrix.PathEntry.rxCoord_eq_sin e

@[grind =]
theorem PathEntry.rxCoord_apply (e : PathEntry) : e.rxCoord = Real.sin e.rxAngle :=
  PaperLib.Matrix.PathEntry.rxCoord_eq_sin e

/-- Transmit spatial coordinate `u_t = sin(ψ_t)` recovered at the base station. -/
noncomputable abbrev PathEntry.txCoord (e : PathEntry) : ℝ :=
  PaperLib.Matrix.PathEntry.txCoord e

/-- Definitional equation for `PathEntry.txCoord`. -/
theorem PathEntry.txCoord_def (e : PathEntry) : e.txCoord = Real.sin e.txAngle :=
  PaperLib.Matrix.PathEntry.txCoord_eq_sin e

@[grind =]
theorem PathEntry.txCoord_apply (e : PathEntry) : e.txCoord = Real.sin e.txAngle :=
  PaperLib.Matrix.PathEntry.txCoord_eq_sin e

/-- Constructs a `PathEntry` from complex gain `g` and spatial coordinates `u_r, u_t`. -/
noncomputable abbrev PathEntry.ofCoords (g : ℂ) (u_r u_t : ℝ) : PathEntry :=
  PaperLib.Matrix.PathEntry.ofCoords g u_r u_t

/-- Definitional equation for `PathEntry.ofCoords`. -/
theorem PathEntry.ofCoords_def (g : ℂ) (u_r u_t : ℝ) :
    PathEntry.ofCoords g u_r u_t =
      ⟨g.re, g.im, effectiveAngle u_r, effectiveAngle u_t⟩ :=
  PaperLib.Matrix.PathEntry.ext
    (PaperLib.Matrix.PathEntry.ofCoords_gainRe g u_r u_t)
    (PaperLib.Matrix.PathEntry.ofCoords_gainIm g u_r u_t)
    (PaperLib.Matrix.PathEntry.ofCoords_rxAngle g u_r u_t)
    (PaperLib.Matrix.PathEntry.ofCoords_txAngle g u_r u_t)

@[grind =]
theorem PathEntry.ofCoords_gainRe (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gainRe = g.re :=
  PaperLib.Matrix.PathEntry.ofCoords_gainRe g u_r u_t

@[grind =]
theorem PathEntry.ofCoords_gainIm (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gainIm = g.im :=
  PaperLib.Matrix.PathEntry.ofCoords_gainIm g u_r u_t

@[grind =]
theorem PathEntry.ofCoords_rxAngle (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).rxAngle = effectiveAngle u_r :=
  PaperLib.Matrix.PathEntry.ofCoords_rxAngle g u_r u_t

@[grind =]
theorem PathEntry.ofCoords_txAngle (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).txAngle = effectiveAngle u_t :=
  PaperLib.Matrix.PathEntry.ofCoords_txAngle g u_r u_t

theorem PathEntry.ofCoords_gain (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gain = g :=
  PaperLib.Matrix.PathEntry.ofCoords_gain g u_r u_t

/-- Unquantized real payload size `4 * K` for `K` transmitted path entries. -/
def realPayloadSize (K : ℕ) : ℕ :=
  4 * K

/-- Definitional equation for `realPayloadSize`. -/
theorem realPayloadSize_def (K : ℕ) : realPayloadSize K = 4 * K :=
  rfl

@[simp, grind =]
theorem realPayloadSize_apply (K : ℕ) : realPayloadSize K = 4 * K :=
  rfl

/-- Analytical base-station reconstruction of an `N_r × N_t` channel matrix from `K` reported
path entries. -/
noncomputable abbrev reconstructChannel (N_r N_t K : ℕ)
    (paths : Fin K → PathEntry) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.reconstructChannel N_r N_t K paths

/-- Definitional equation for `reconstructChannel`. -/
theorem reconstructChannel_def (N_r N_t K : ℕ) (paths : Fin K → PathEntry) :
    reconstructChannel N_r N_t K paths =
      ∑ k : Fin K, (paths k).gain • pathAtom N_r N_t (paths k).rxCoord (paths k).txCoord := by
  ext i j
  refine (PaperLib.Matrix.reconstructChannel_apply N_r N_t K paths i j).trans ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.pathAtom_apply,
    mul_assoc]

@[grind =]
theorem reconstructChannel_apply (N_r N_t K : ℕ) (paths : Fin K → PathEntry)
    (i : Fin N_r) (j : Fin N_t) :
    reconstructChannel N_r N_t K paths i j =
      ∑ k : Fin K,
        (paths k).gain *
          steeringVector N_r (paths k).rxCoord i *
          star (steeringVector N_t (paths k).txCoord j) :=
  PaperLib.Matrix.reconstructChannel_apply N_r N_t K paths i j

/-! ### 3. Direction Grids and Matched-Filter Dictionaries -/

/-- Two-dimensional spatial direction grid `(rxGrid, txGrid)` of candidate receive and transmit
spatial coordinates. -/
abbrev DirectionGrid (R_r R_t : ℕ) : Type :=
  PaperLib.Matrix.DirectionGrid R_r R_t

/-- Uniformly spaced 1D spatial coordinate grid of size `R` spanning `[-uMax, uMax]`,
centered at `0` when `R ≤ 1`. -/
noncomputable abbrev uniformGridAxis (R : ℕ) (uMax : ℝ) : Fin R → ℝ :=
  PaperLib.Matrix.uniformGridAxis R uMax

/-- Definitional equation for `uniformGridAxis`. -/
theorem uniformGridAxis_def (R : ℕ) (uMax : ℝ) :
    uniformGridAxis R uMax =
      fun (i : Fin R) ↦
        if R ≤ 1 then 0 else -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1)) :=
  funext (PaperLib.Matrix.uniformGridAxis_apply R uMax)

@[grind =]
theorem uniformGridAxis_apply (R : ℕ) (uMax : ℝ) (i : Fin R) :
    uniformGridAxis R uMax i =
      if R ≤ 1 then 0 else -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1)) :=
  PaperLib.Matrix.uniformGridAxis_apply R uMax i

/-- Evaluation of `uniformGridAxis` when `2 ≤ R`. -/
theorem uniformGridAxis_of_two_le {R : ℕ} (hR : 2 ≤ R) (uMax : ℝ) (i : Fin R) :
    uniformGridAxis R uMax i = -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1)) :=
  PaperLib.Matrix.uniformGridAxis_of_two_le hR uMax i

/-- Uniform 2D direction grid of size `R_r × R_t` over `[-uMax, uMax] × [-uMax, uMax]`. -/
noncomputable abbrev uniformDirectionGrid (R_r R_t : ℕ) (uMax : ℝ) : DirectionGrid R_r R_t :=
  PaperLib.Matrix.uniformDirectionGrid R_r R_t uMax

/-- Definitional equation for `uniformDirectionGrid`. -/
theorem uniformDirectionGrid_def (R_r R_t : ℕ) (uMax : ℝ) :
    uniformDirectionGrid R_r R_t uMax =
      ⟨uniformGridAxis R_r uMax, uniformGridAxis R_t uMax⟩ :=
  PaperLib.Matrix.DirectionGrid.ext
    (PaperLib.Matrix.uniformDirectionGrid_rxGrid R_r R_t uMax)
    (PaperLib.Matrix.uniformDirectionGrid_txGrid R_r R_t uMax)

@[grind =]
theorem uniformDirectionGrid_rxGrid (R_r R_t : ℕ) (uMax : ℝ) :
    (uniformDirectionGrid R_r R_t uMax).rxGrid = uniformGridAxis R_r uMax :=
  PaperLib.Matrix.uniformDirectionGrid_rxGrid R_r R_t uMax

@[grind =]
theorem uniformDirectionGrid_txGrid (R_r R_t : ℕ) (uMax : ℝ) :
    (uniformDirectionGrid R_r R_t uMax).txGrid = uniformGridAxis R_t uMax :=
  PaperLib.Matrix.uniformDirectionGrid_txGrid R_r R_t uMax

/-- Reference ASU receive antenna count `N_r = 32`. -/
def asuNumRx : ℕ := 32

/-- Reference ASU transmit antenna count `N_t = 32`. -/
def asuNumTx : ℕ := 32

/-- Reference ASU per-axis direction grid size `R = 28`. -/
def asuGridSize : ℕ := 28

/-- Reference ASU spatial coordinate bound `sin(75°)` for a `75°` field of view. -/
noncomputable def asuMaxCoord : ℝ :=
  Real.sin (75 * Real.pi / 180)

/-- Definitional equation for `asuMaxCoord`. -/
theorem asuMaxCoord_def : asuMaxCoord = Real.sin (75 * Real.pi / 180) :=
  rfl

/-- Reference ASU `28 × 28` uniform direction grid over `[-sin(75°), sin(75°)]^2` for
`N_r = N_t = 32` arrays. -/
noncomputable def asuReferenceGrid : DirectionGrid 28 28 :=
  uniformDirectionGrid 28 28 asuMaxCoord

/-- Definitional equation for `asuReferenceGrid`. -/
theorem asuReferenceGrid_def :
    asuReferenceGrid = uniformDirectionGrid 28 28 asuMaxCoord :=
  rfl

@[simp, grind =]
theorem asuReferenceGrid_rxGrid :
    asuReferenceGrid.rxGrid = uniformGridAxis 28 asuMaxCoord := by
  rw [asuReferenceGrid_def, uniformDirectionGrid_rxGrid]

@[simp, grind =]
theorem asuReferenceGrid_txGrid :
    asuReferenceGrid.txGrid = uniformGridAxis 28 asuMaxCoord := by
  rw [asuReferenceGrid_def, uniformDirectionGrid_txGrid]

/-- Grid dictionary atom `D_{ij} = a_{N_r}(u^r_i) a_{N_t}(u^t_j)^H`. -/
noncomputable abbrev dictAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.dictAtom N_r N_t R_r R_t grid i j

/-- Definitional equation for `dictAtom`. -/
theorem dictAtom_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    dictAtom N_r N_t R_r R_t grid i j =
      pathAtom N_r N_t (grid.rxGrid i) (grid.txGrid j) := by
  ext m n
  exact (PaperLib.Matrix.dictAtom_apply N_r N_t R_r R_t grid i j m n).trans
    (PaperLib.Matrix.pathAtom_apply N_r N_t (grid.rxGrid i) (grid.txGrid j) m n).symm

@[grind =]
theorem dictAtom_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtom N_r N_t R_r R_t grid i j m n =
      steeringVector N_r (grid.rxGrid i) m * star (steeringVector N_t (grid.txGrid j) n) :=
  PaperLib.Matrix.dictAtom_apply N_r N_t R_r R_t grid i j m n

/-- Receive-side first-order derivative dictionary atom
`D^r_{ij} = a'_{N_r}(u^r_i) a_{N_t}(u^t_j)^H`. -/
noncomputable abbrev dictAtomDerivR (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.dictAtomDerivR N_r N_t R_r R_t grid i j

/-- Definitional equation for `dictAtomDerivR`. -/
theorem dictAtomDerivR_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    dictAtomDerivR N_r N_t R_r R_t grid i j =
      Matrix.vecMulVec (steeringVectorDeriv N_r (grid.rxGrid i))
        (star (steeringVector N_t (grid.txGrid j))) := by
  ext m n
  exact PaperLib.Matrix.dictAtomDerivR_apply N_r N_t R_r R_t grid i j m n

@[grind =]
theorem dictAtomDerivR_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtomDerivR N_r N_t R_r R_t grid i j m n =
      steeringVectorDeriv N_r (grid.rxGrid i) m *
        star (steeringVector N_t (grid.txGrid j) n) :=
  PaperLib.Matrix.dictAtomDerivR_apply N_r N_t R_r R_t grid i j m n

/-- Transmit-side first-order derivative dictionary atom
`D^t_{ij} = a_{N_r}(u^r_i) a'_{N_t}(u^t_j)^H`. -/
noncomputable abbrev dictAtomDerivT (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  PaperLib.Matrix.dictAtomDerivT N_r N_t R_r R_t grid i j

/-- Definitional equation for `dictAtomDerivT`. -/
theorem dictAtomDerivT_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    dictAtomDerivT N_r N_t R_r R_t grid i j =
      Matrix.vecMulVec (steeringVector N_r (grid.rxGrid i))
        (star (steeringVectorDeriv N_t (grid.txGrid j))) := by
  ext m n
  exact PaperLib.Matrix.dictAtomDerivT_apply N_r N_t R_r R_t grid i j m n

@[grind =]
theorem dictAtomDerivT_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtomDerivT N_r N_t R_r R_t grid i j m n =
      steeringVector N_r (grid.rxGrid i) m *
        star (steeringVectorDeriv N_t (grid.txGrid j) n) :=
  PaperLib.Matrix.dictAtomDerivT_apply N_r N_t R_r R_t grid i j m n

/-! ### 4. Frobenius Inner Product, Channel Normalization, and Evidence Map -/

/-- Frobenius inner product `⟨A, B⟩_F = tr(A^H B)` on complex matrices. -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ℂ :=
  Matrix.trace (Aᴴ * B)

/-- Definitional equation for `frobeniusInner`. -/
theorem frobeniusInner_def {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusInner A B = Matrix.trace (Aᴴ * B) :=
  rfl

/-- Entrywise double-sum formula `⟨A, B⟩_F = ∑ i, ∑ j, star (A i j) * B i j`. -/
theorem frobeniusInner_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusInner A B = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
  rw [frobeniusInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i, ∑ j, |A_{ij}|^2`. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (A i j)

/-- Definitional equation for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, Complex.normSq (A i j) :=
  rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Self Frobenius inner product equals the complex-cast squared Frobenius norm. -/
theorem frobeniusInner_self_eq_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusInner A A = (frobeniusNormSq A : ℂ) := by
  rw [frobeniusInner_eq_sum, frobeniusNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Real part of `⟨A, A⟩_F` equals `frobeniusNormSq A`. -/
theorem frobeniusNormSq_eq_re_frobeniusInner {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (frobeniusInner A A).re := by
  rw [frobeniusInner_self_eq_frobeniusNormSq, Complex.ofReal_re]

/-- Channel Frobenius scale `h_scale = ‖H‖_F`. -/
noncomputable def channelScale {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobeniusNormSq H)

/-- Definitional equation for `channelScale`. -/
theorem channelScale_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    channelScale H = Real.sqrt (frobeniusNormSq H) :=
  rfl

/-- Nonnegativity of `channelScale`. -/
theorem channelScale_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    0 ≤ channelScale H :=
  Real.sqrt_nonneg _

/-- Square of `channelScale H` equals `frobeniusNormSq H`. -/
theorem channelScale_sq {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    channelScale H ^ 2 = frobeniusNormSq H := by
  rw [channelScale_def, Real.sq_sqrt (frobeniusNormSq_nonneg H)]

/-- Bridge between `channelScale H` and Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem channelScale_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    channelScale H = (open scoped Matrix.Norms.Frobenius in ‖H‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [channelScale_def, frobeniusNormSq_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, Real.rpow_two]

/-- Frobenius-normalized channel `H_norm = h_scale⁻¹ • H` (which equals `0` when `H = 0`). -/
noncomputable abbrev normalizedChannel {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) : Matrix m n ℂ :=
  PaperLib.Matrix.normalizedChannel H

/-- Definitional equation for `normalizedChannel`. -/
theorem normalizedChannel_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    normalizedChannel H = ((channelScale H : ℝ)⁻¹ : ℂ) • H := by
  ext i j
  refine (PaperLib.Matrix.normalizedChannel_apply H i j).trans ?_
  rw [channelScale_eq_frobenius_norm]
  simp

@[grind =]
theorem normalizedChannel_apply {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (i : m) (j : n) :
    normalizedChannel H i j = ((channelScale H : ℝ)⁻¹ : ℂ) * H i j := by
  rw [normalizedChannel_def]
  rfl

/-- Matched-filter evidence map `C_{ij} = ⟨D_{ij}, H⟩_F` over the direction grid. -/
noncomputable abbrev evidenceMap (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin R_r) (Fin R_t) ℂ :=
  PaperLib.Matrix.evidenceMap N_r N_t R_r R_t grid H

/-- Definitional equation for `evidenceMap`. -/
theorem evidenceMap_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    evidenceMap N_r N_t R_r R_t grid H =
      fun i j ↦ frobeniusInner (dictAtom N_r N_t R_r R_t grid i j) H := by
  ext i j
  exact PaperLib.Matrix.evidenceMap_apply N_r N_t R_r R_t grid H i j

@[grind =]
theorem evidenceMap_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (i : Fin R_r) (j : Fin R_t) :
    evidenceMap N_r N_t R_r R_t grid H i j =
      frobeniusInner (dictAtom N_r N_t R_r R_t grid i j) H :=
  PaperLib.Matrix.evidenceMap_apply N_r N_t R_r R_t grid H i j

/-! ### 5. One-Dimensional Matched-Filter Footprints and Footprint Matrices -/

/-- One-dimensional receive matched-filter footprint `b_r[i] = a_{N_r}(u^r_i)^H a_{N_r}(u_r)`. -/
noncomputable abbrev receiveFootprint (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : ℝ) : Fin R_r → ℂ :=
  PaperLib.Matrix.receiveFootprint N_r R_r rxGrid u_r

/-- Definitional equation for `receiveFootprint`. -/
theorem receiveFootprint_def (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : ℝ) :
    receiveFootprint N_r R_r rxGrid u_r =
      fun i ↦
        ∑ n : Fin N_r, star (steeringVector N_r (rxGrid i) n) * steeringVector N_r u_r n :=
  funext (PaperLib.Matrix.receiveFootprint_apply N_r R_r rxGrid u_r)

@[grind =]
theorem receiveFootprint_apply (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : ℝ) (i : Fin R_r) :
    receiveFootprint N_r R_r rxGrid u_r i =
      ∑ n : Fin N_r, star (steeringVector N_r (rxGrid i) n) * steeringVector N_r u_r n :=
  PaperLib.Matrix.receiveFootprint_apply N_r R_r rxGrid u_r i

/-- One-dimensional transmit matched-filter footprint
`b_t[j] = a_{N_t}(u^t_j)^H a_{N_t}(u_t)`. -/
noncomputable abbrev transmitFootprint (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : ℝ) : Fin R_t → ℂ :=
  PaperLib.Matrix.transmitFootprint N_t R_t txGrid u_t

/-- Definitional equation for `transmitFootprint`. -/
theorem transmitFootprint_def (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ) (u_t : ℝ) :
    transmitFootprint N_t R_t txGrid u_t =
      fun j ↦
        ∑ n : Fin N_t, star (steeringVector N_t (txGrid j) n) * steeringVector N_t u_t n :=
  funext (PaperLib.Matrix.transmitFootprint_apply N_t R_t txGrid u_t)

@[grind =]
theorem transmitFootprint_apply (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : ℝ) (j : Fin R_t) :
    transmitFootprint N_t R_t txGrid u_t j =
      ∑ n : Fin N_t, star (steeringVector N_t (txGrid j) n) * steeringVector N_t u_t n :=
  PaperLib.Matrix.transmitFootprint_apply N_t R_t txGrid u_t j

/-- Receive footprint matrix `B_r ∈ ℂ^{R_r × K}` whose `k`-th column is
`receiveFootprint N_r R_r rxGrid (u_r k)`. -/
noncomputable abbrev footprintMatrixR (N_r R_r K : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : Fin K → ℝ) : Matrix (Fin R_r) (Fin K) ℂ :=
  PaperLib.Matrix.footprintMatrixR N_r R_r K rxGrid u_r

/-- Definitional equation for `footprintMatrixR`. -/
theorem footprintMatrixR_def (N_r R_r K : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : Fin K → ℝ) :
    footprintMatrixR N_r R_r K rxGrid u_r =
      fun i k ↦ receiveFootprint N_r R_r rxGrid (u_r k) i := by
  ext i k
  exact PaperLib.Matrix.footprintMatrixR_apply N_r R_r K rxGrid u_r i k

@[grind =]
theorem footprintMatrixR_apply (N_r R_r K : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : Fin K → ℝ)
    (i : Fin R_r) (k : Fin K) :
    footprintMatrixR N_r R_r K rxGrid u_r i k =
      receiveFootprint N_r R_r rxGrid (u_r k) i :=
  PaperLib.Matrix.footprintMatrixR_apply N_r R_r K rxGrid u_r i k

/-- Transmit footprint matrix `B_t ∈ ℂ^{R_t × K}` whose `k`-th column is
`transmitFootprint N_t R_t txGrid (u_t k)`. -/
noncomputable abbrev footprintMatrixT (N_t R_t K : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : Fin K → ℝ) : Matrix (Fin R_t) (Fin K) ℂ :=
  PaperLib.Matrix.footprintMatrixT N_t R_t K txGrid u_t

/-- Definitional equation for `footprintMatrixT`. -/
theorem footprintMatrixT_def (N_t R_t K : ℕ) (txGrid : Fin R_t → ℝ) (u_t : Fin K → ℝ) :
    footprintMatrixT N_t R_t K txGrid u_t =
      fun j k ↦ transmitFootprint N_t R_t txGrid (u_t k) j := by
  ext j k
  exact PaperLib.Matrix.footprintMatrixT_apply N_t R_t K txGrid u_t j k

@[grind =]
theorem footprintMatrixT_apply (N_t R_t K : ℕ) (txGrid : Fin R_t → ℝ) (u_t : Fin K → ℝ)
    (j : Fin R_t) (k : Fin K) :
    footprintMatrixT N_t R_t K txGrid u_t j k =
      transmitFootprint N_t R_t txGrid (u_t k) j :=
  PaperLib.Matrix.footprintMatrixT_apply N_t R_t K txGrid u_t j k

end Papers.arxiv_2608_18522
