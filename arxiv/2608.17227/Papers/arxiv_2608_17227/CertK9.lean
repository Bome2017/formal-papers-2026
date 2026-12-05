module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.CertVerifier
public import Papers.arxiv_2608_17227.NecessaryConditions

/-!
# Edge-Label Matrix and Canonical Cycle-List Certificate for $K_{9, 19, 23}$

This module formalizes the human-readable $5$-cycle decomposition certificate for the complete
tripartite graph $K_{9, 19, 23}$ ($815$ edges, $163$ cycles), together with its three cross-part
edge-label matrices $(M_{AB}, M_{AC}, M_{BC})$, canonical dihedral representatives, lexicographic
ordering, and forced singleton-type counts $(x_A, x_B, x_C) = (137, 22, 4)$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_17227.certK_9_19_23`: balanced `BatchTree` encoding the $163$ canonical
  $5$-cycles of $K_{9, 19, 23}$ in exact order `001`..`163`.
* `Papers.arxiv_2608_17227.matrixK9_AB`, `Papers.arxiv_2608_17227.matrixK9_AC`,
  `Papers.arxiv_2608_17227.matrixK9_BC`: the $9 \times 19$, $9 \times 23$, and $19 \times 23$
  cross-part edge-label matrices for $K_{9, 19, 23}$.
* `Papers.arxiv_2608_17227.checkEdgeLabelMatrices_K_9_19_23`,
  `Papers.arxiv_2608_17227.checkTree_K_9_19_23`,
  `Papers.arxiv_2608_17227.certK_9_19_23_cycles_length`,
  `Papers.arxiv_2608_17227.certK_9_19_23_first_cycle`,
  `Papers.arxiv_2608_17227.matrixK9_dims`,
  `Papers.arxiv_2608_17227.matrixK9_AB_entry_iff`,
  `Papers.arxiv_2608_17227.matrixK9_AC_entry_iff`,
  `Papers.arxiv_2608_17227.matrixK9_BC_entry_iff`: kernel verification of the certificate,
  matrix shapes, worked first-cycle example, and cell-by-cell correspondence between the matrices
  and the $163$ cycles.
* `Papers.arxiv_2608_17227.VertCoordsLt`, `Papers.arxiv_2608_17227.CycleCoordsLt`,
  `Papers.arxiv_2608_17227.CycleCoordsLe`, `Papers.arxiv_2608_17227.dihedralCycleCoords`,
  `Papers.arxiv_2608_17227.certK_9_19_23_dihedral_canonical`,
  `Papers.arxiv_2608_17227.certK_9_19_23_lex_sorted`: verification that each of the $163$
  cycles is lexicographically minimal under rotation and reversal and that the cycle list is
  strictly lexicographically sorted.
* `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_K_9_19_23`: $5$-cycle decomposition of
  `completeTripartiteGraph 9 19 23`.
* `Papers.arxiv_2608_17227.k9_19_23_decomp_counts`: $163$-cycle decomposition of
  `completeTripartiteGraph 9 19 23` with `#edgeFinset = 815` and singleton counts
  `(137, 22, 4)`.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (arXiv:2608.17227v1):

* Appendix A (`\label{app:k9matrix}`, lines 800–891): `matrixK9_AB` (lines 825–833),
  `matrixK9_AC` (lines 841–849), `matrixK9_BC` (lines 862–880),
  `checkEdgeLabelMatrices_K_9_19_23`, `certK_9_19_23_first_cycle` (lines 811–815),
  `certK_9_19_23_dihedral_canonical` and `certK_9_19_23_lex_sorted` (lines 803–805),
  `matrixK9_dims`, `matrixK9_AB_entry_iff`, `matrixK9_AC_entry_iff`, `matrixK9_BC_entry_iff`
  (lines 885–889), `k9_19_23_decomp_counts` (lines 803–809).
* Appendix B (`\label{app:k9cycles}`, lines 893–1069): `certK_9_19_23` (lines 905–1067),
  `checkTree_K_9_19_23`, `certK_9_19_23_cycles_length`,
  `hasFiveCycleDecomposition_K_9_19_23`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

/-! ### Canonical Cycle-List Certificate and Edge-Label Matrices for $K_{9, 19, 23}$ -/

private def certK9_q0 : BatchTree :=
  (.node
   (.node
    (.leaf 0x18b088a4600854693450086428e440084408343008f5295420095408141008041014000)
    (.node
     (.leaf 0x18c49834d008d4b914c0089458b4b00944e804a00814393490087479548008e48864700)
     (.leaf 0x19247049100964c048200884b935200934f9551008a4b825000834b904f00904c954e00)))
   (.node
    (.leaf 0x151068b4801874e8b47018c4c8946018e4b854501854e88440180489443018951814201)
    (.node
     (.leaf 0x18a4e914f018251924e018444954d01934a854c018650894b018d518b4a01944f804901)
     (.leaf 0x185418e40029506448f019151078b0190074f830192034881018802815201964e835001))))

private def certK9_q1 : BatchTree :=
  (.node
   (.node
    (.leaf 0x1924491470295459246028b468845029047894402944b844302518803420280448b4102)
    (.node
     (.leaf 0x189528b4f028342904e028749824d028f03934c028645814b028e439149024a06884802)
     (.leaf 0x1804788410386418c400396044893029152038a028c460684028d0592520282478a5002)))
   (.node
    (.leaf 0x18b42924a03844d884903874f8147038c478e4603834682450385489044039440894303)
    (.node
     (.leaf 0x189488a510396058b50039142824f03814a894e0390498b4d0395508f4c038e52864b03)
     (.leaf 0x19046914504884c82440492409043048a44854204804294410489418a40048d4e068203))))

private def certK9_q2 : BatchTree :=
  (.node
   (.node
    (.leaf 0x1864e8e4f048550934e048452944d048745964b048e4c864a04944a8449048c44864604)
    (.node
     (.leaf 0x1804590410583418d40059507478f0493054c8b04814c8a520483449351048d4c925004)
     (.leaf 0x1890783480581448d470584479446058c508e4505854f9644058f408243059051964205)))
   (.node
    (.leaf 0x187489650058252884f058850814e059451804d058e4a954b0586518f4a059543964905)
    (.node
     (.leaf 0x196468d45069449854306924f8d420680439241068f4193400691508d52058a06835105)
     (.leaf 0x189428a4f068e49814d069347834c06864f8f4b068c438d49068107924806874a964706))))

private def certK9_q3 : BatchTree :=
  (.node
   (.node
    (.leaf 0x188408b43078a4a8842078046954107844191400791074a8d06904a8352068551875006)
    (.node
     (.leaf 0x18f42874c07944c804b0787438a4907824a91480793088146078c4e8f45078552874407)
     (.leaf 0x18d4d934208804087410882419640088e518c520796529050078d48824e078649924d07)))
   (.node
    (.leaf 0x188438f490883458c4808964d8547088e4d8f4608914d8a450884459444088540864308)
    (.node
     (.leaf 0x18c42845008924b8c4f088f48844e089549894d088746844c08904d874b08864d8c4a08)
     (.leaf 0x19450805208894f845108))))

/-- Balanced `BatchTree` packing the $163$ canonical $5$-cycles (`001`..`163`) of
$K_{9, 19, 23}$ ($7$ cycles per leaf in exact index order). -/
def certK_9_19_23 : BatchTree :=
  .node (.node certK9_q0 certK9_q1) (.node certK9_q2 certK9_q3)

/-- The $9 \times 19$ cross-part edge-label matrix $M_{AB}$ for $K_{9, 19, 23}$, recording the
$1$-indexed cycle label (`1`..`163`) of each edge $\{A_i, B_j\}$. -/
def matrixK9_AB : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
   [1, 1, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 28, 37],
   [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 50, 52, 53, 54, 55, 56, 57, 44, 58],
   [62, 63, 44, 64, 65, 66, 67, 68, 38, 69, 70, 71, 72, 73, 74, 75, 76, 77, 60],
   [79, 80, 81, 82, 83, 84, 85, 21, 61, 86, 87, 88, 20, 89, 90, 91, 92, 93, 94],
   [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
    95, 109, 110, 111, 112, 113, 114],
   [115, 116, 117, 118, 41, 119, 59, 120, 121, 122, 50, 123, 124, 125, 78, 126, 127, 28, 128],
   [130, 131, 132, 133, 134, 135, 136, 96, 137, 138, 129, 139,
    140, 141, 142, 39, 143, 40, 144],
   [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156,
    157, 158, 159, 160, 161, 162, 163]]

/-- The $9 \times 23$ cross-part edge-label matrix $M_{AC}$ for $K_{9, 19, 23}$, recording the
$1$-indexed cycle label (`1`..`163`) of each edge $\{A_i, C_j\}$. -/
def matrixK9_AC : List (List ℕ) :=
  [[1, 10, 20, 16, 4, 6, 5, 9, 19, 12, 17, 7, 14, 13, 8, 3, 15, 21, 21, 18, 11, 2, 20],
   [23, 38, 34, 39, 33, 24, 31, 27, 37, 22, 35, 40,
    26, 30, 25, 41, 39, 40, 38, 32, 29, 41, 36],
   [43, 37, 57, 55, 59, 42, 52, 54, 37, 56, 60, 47,
    59, 58, 51, 53, 46, 60, 49, 61, 45, 48, 61],
   [63, 74, 78, 66, 69, 65, 62, 68, 44, 77, 60, 70,
    67, 78, 71, 53, 73, 75, 38, 53, 64, 72, 76],
   [80, 94, 20, 93, 89, 90, 91, 88, 83, 79, 81, 95,
    85, 92, 87, 96, 84, 21, 82, 95, 86, 96, 61],
   [98, 104, 111, 97, 103, 101, 107, 112, 110, 105, 113, 76,
    102, 58, 108, 100, 99, 114, 58, 95, 109, 106, 76],
   [116, 121, 78, 113, 59, 127, 123, 120, 50, 126, 113, 28,
    122, 129, 125, 115, 128, 129, 117, 124, 118, 41, 119],
   [131, 121, 137, 105, 130, 134, 141, 138, 133, 105, 132, 40,
    135, 142, 144, 140, 39, 129, 121, 136, 139, 96, 143],
   [146, 136, 145, 153, 149, 148, 155, 157, 154, 162, 7, 7,
    161, 147, 151, 159, 156, 150, 160, 136, 163, 158, 152]]

/-- The $19 \times 23$ cross-part edge-label matrix $M_{BC}$ for $K_{9, 19, 23}$, recording the
$1$-indexed cycle label (`1`..`163`) of each edge $\{B_i, C_j\}$. -/
def matrixK9_BC : List (List ℕ) :=
  [[146, 2, 100, 4, 4, 148, 148, 146, 133, 64, 79, 133,
    62, 97, 42, 100, 82, 130, 82, 115, 64, 2, 145],
   [1, 2, 145, 97, 130, 42, 62, 146, 63, 79, 79, 43,
    62, 97, 42, 115, 98, 130, 116, 115, 80, 131, 145],
   [80, 22, 75, 55, 161, 81, 5, 140, 132, 126, 126, 70,
    161, 117, 5, 140, 55, 75, 70, 147, 80, 3, 99],
   [116, 10, 100, 4, 45, 118, 148, 138, 154, 64, 138, 133,
    122, 122, 51, 154, 82, 51, 116, 10, 23, 106, 106],
   [43, 104, 83, 93, 33, 81, 85, 134, 24, 46, 81, 43,
    85, 104, 5, 41, 65, 49, 49, 93, 149, 33, 101],
   [98, 52, 66, 153, 149, 25, 52, 88, 47, 12, 150, 12,
    153, 119, 102, 135, 98, 84, 48, 6, 149, 48, 88],
   [131, 136, 66, 66, 157, 6, 85, 157, 47, 26, 7, 47,
    59, 119, 67, 151, 84, 84, 48, 6, 103, 131, 119],
   [63, 68, 57, 124, 103, 152, 8, 9, 63, 46, 57, 27,
    67, 104, 67, 96, 46, 49, 21, 124, 103, 9, 120],
   [23, 38, 142, 105, 159, 65, 8, 112, 50, 77, 77, 28,
    153, 142, 8, 159, 65, 137, 121, 61, 23, 9, 112],
   [29, 125, 54, 14, 86, 118, 141, 54, 69, 158, 138, 73,
    14, 122, 125, 154, 73, 51, 141, 10, 118, 158, 106],
   [11, 74, 137, 128, 86, 32, 87, 120, 132, 74, 132, 30,
    155, 129, 108, 107, 128, 137, 70, 32, 86, 108, 120],
   [139, 52, 17, 16, 45, 25, 71, 156, 19, 31, 17, 12,
    160, 13, 25, 123, 16, 13, 160, 19, 45, 108, 88],
   [139, 94, 83, 124, 157, 32, 87, 140, 83, 26, 94, 95,
    26, 92, 87, 72, 15, 13, 92, 53, 139, 15, 20],
   [109, 125, 54, 14, 69, 152, 155, 156, 69, 158, 150, 73,
    155, 147, 151, 151, 156, 150, 141, 147, 89, 33, 152],
   [11, 110, 142, 36, 159, 24, 91, 27, 24, 74, 35, 27,
    135, 78, 91, 135, 55, 35, 34, 90, 11, 15, 36],
   [29, 68, 75, 39, 162, 101, 123, 68, 111, 162, 126, 56,
    160, 117, 91, 123, 16, 35, 117, 18, 29, 18, 101],
   [163, 110, 17, 36, 161, 90, 31, 127, 110, 31, 57, 76,
    102, 114, 102, 72, 143, 114, 92, 90, 163, 72, 112],
   [109, 22, 34, 113, 162, 127, 107, 127, 44, 22, 77, 30,
    144, 30, 144, 107, 99, 40, 34, 93, 109, 18, 99],
   [163, 37, 111, 128, 89, 134, 71, 134, 111, 56, 94, 56,
    144, 114, 71, 3, 143, 60, 58, 19, 89, 3, 143]]

/-! ### Kernel Verification of Certificate and Matrix Correspondence -/

private lemma checkCyclesAgainstMatrices_append (mAB mAC mBC : List (List ℕ)) :
    ∀ (cs1 cs2 : List CycleCoords) (label : ℕ),
      checkCyclesAgainstMatrices mAB mAC mBC label (cs1 ++ cs2) =
        (checkCyclesAgainstMatrices mAB mAC mBC label cs1 &&
          checkCyclesAgainstMatrices mAB mAC mBC (label + cs1.length) cs2)
  | [], cs2, label => by
    change checkCyclesAgainstMatrices mAB mAC mBC label cs2 =
      (true && checkCyclesAgainstMatrices mAB mAC mBC (label + 0) cs2)
    simp
  | c :: cs1, cs2, label => by
    change (checkOneCycleAgainstMatrices mAB mAC mBC label c &&
        checkCyclesAgainstMatrices mAB mAC mBC (label + 1) (cs1 ++ cs2)) =
      ((checkOneCycleAgainstMatrices mAB mAC mBC label c &&
        checkCyclesAgainstMatrices mAB mAC mBC (label + 1) cs1) &&
        checkCyclesAgainstMatrices mAB mAC mBC (label + (cs1.length + 1)) cs2)
    rw [checkCyclesAgainstMatrices_append mAB mAC mBC cs1 cs2 (label + 1), Bool.and_assoc]
    have hadd : label + 1 + cs1.length = label + (cs1.length + 1) := by omega
    rw [hadd]

private lemma certK9_q0_len : certK9_q0.toCycleList.length = 42 := by rfl

private lemma certK9_q1_len : certK9_q1.toCycleList.length = 42 := by rfl

private lemma certK9_q2_len : certK9_q2.toCycleList.length = 42 := by rfl

private lemma checkCycles_q0 :
    checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 1 certK9_q0.toCycleList =
      true := by
  rfl

private lemma checkCycles_q1 :
    checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 43 certK9_q1.toCycleList =
      true := by
  rfl

private lemma checkCycles_q2 :
    checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 85 certK9_q2.toCycleList =
      true := by
  rfl

private lemma checkCycles_q3 :
    checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 127 certK9_q3.toCycleList =
      true := by
  rfl

/-- Full verification of `certK_9_19_23` and the three edge-label matrices
`(matrixK9_AB, matrixK9_AC, matrixK9_BC)` for $K_{9, 19, 23}$. -/
theorem checkEdgeLabelMatrices_K_9_19_23 :
    checkEdgeLabelMatrices 9 19 23 certK_9_19_23 matrixK9_AB matrixK9_AC matrixK9_BC = true := by
  have htr : checkTree 9 19 23 certK_9_19_23 = true := by rfl
  have hdAB : checkMatrixDims 9 19 matrixK9_AB = true := by rfl
  have hdAC : checkMatrixDims 9 23 matrixK9_AC = true := by rfl
  have hdBC : checkMatrixDims 19 23 matrixK9_BC = true := by rfl
  have hcyc : checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 1
      certK_9_19_23.toCycleList = true := by
    change checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 1
      ((certK9_q0.toCycleList ++ certK9_q1.toCycleList) ++
        (certK9_q2.toCycleList ++ certK9_q3.toCycleList)) = true
    rw [checkCyclesAgainstMatrices_append, checkCyclesAgainstMatrices_append,
      List.length_append, certK9_q0_len, certK9_q1_len,
      checkCyclesAgainstMatrices_append, certK9_q2_len,
      checkCycles_q0, checkCycles_q1, checkCycles_q2, checkCycles_q3]
    rfl
  change (checkTree 9 19 23 certK_9_19_23 &&
    checkMatrixDims 9 19 matrixK9_AB &&
    checkMatrixDims 9 23 matrixK9_AC &&
    checkMatrixDims 19 23 matrixK9_BC &&
    checkCyclesAgainstMatrices matrixK9_AB matrixK9_AC matrixK9_BC 1
      certK_9_19_23.toCycleList) = true
  rw [htr, hdAB, hdAC, hdBC, hcyc]
  rfl

/-- The packed certificate `certK_9_19_23` passes the independent $5$-cycle decomposition checker
`checkTree 9 19 23`. -/
theorem checkTree_K_9_19_23 :
    checkTree 9 19 23 certK_9_19_23 = true :=
  checkTree_of_checkEdgeLabelMatrices checkEdgeLabelMatrices_K_9_19_23

/-- The decoded cycle list of `certK_9_19_23` contains exactly $163$ cycles. -/
theorem certK_9_19_23_cycles_length :
    certK_9_19_23.toCycleList.length = 163 := by
  have h5 := checkTree_cycles_length checkTree_K_9_19_23
  omega

/-- The first cycle (`001`) of `certK_9_19_23` is $A_0 B_0 A_1 B_1 C_0 A_0$, encoded as
`((0, 0), (1, 0), (0, 1), (1, 1), (2, 0))`. -/
theorem certK_9_19_23_first_cycle :
    certK_9_19_23.toCycleList[0]? = some ((0, 0), (1, 0), (0, 1), (1, 1), (2, 0)) := by
  rfl

/-- Shape verification: `matrixK9_AB` is $9 \times 19$, `matrixK9_AC` is $9 \times 23$, and
`matrixK9_BC` is $19 \times 23$. -/
theorem matrixK9_dims :
    matrixK9_AB.length = 9 ∧ (∀ row ∈ matrixK9_AB, row.length = 19) ∧
      matrixK9_AC.length = 9 ∧ (∀ row ∈ matrixK9_AC, row.length = 23) ∧
      matrixK9_BC.length = 19 ∧ (∀ row ∈ matrixK9_BC, row.length = 23) :=
  checkEdgeLabelMatrices_dims checkEdgeLabelMatrices_K_9_19_23

/-- Cell `(i, j)` of `matrixK9_AB` carries $1$-indexed label `k + 1` if and only if edge
`{A_i, B_j}` belongs to the `k`-th decoded cycle of `certK_9_19_23`. -/
theorem matrixK9_AB_entry_iff (i : Fin 9) (j : Fin 19)
    (k : Fin certK_9_19_23.toCycleList.length) :
    listGet2D matrixK9_AB i.val j.val = some (k.val + 1) ↔
      s((⟨0, i⟩ : Σ p : Fin 3, TripartitePart 9 19 23 p), ⟨1, j⟩) ∈
        (decodedCycleWalk checkTree_K_9_19_23 k).edgeSet :=
  checkEdgeLabelMatrices_iff_ab checkEdgeLabelMatrices_K_9_19_23 i j k

/-- Cell `(i, j)` of `matrixK9_AC` carries $1$-indexed label `k + 1` if and only if edge
`{A_i, C_j}` belongs to the `k`-th decoded cycle of `certK_9_19_23`. -/
theorem matrixK9_AC_entry_iff (i : Fin 9) (j : Fin 23)
    (k : Fin certK_9_19_23.toCycleList.length) :
    listGet2D matrixK9_AC i.val j.val = some (k.val + 1) ↔
      s((⟨0, i⟩ : Σ p : Fin 3, TripartitePart 9 19 23 p), ⟨2, j⟩) ∈
        (decodedCycleWalk checkTree_K_9_19_23 k).edgeSet :=
  checkEdgeLabelMatrices_iff_ac checkEdgeLabelMatrices_K_9_19_23 i j k

/-- Cell `(i, j)` of `matrixK9_BC` carries $1$-indexed label `k + 1` if and only if edge
`{B_i, C_j}` belongs to the `k`-th decoded cycle of `certK_9_19_23`. -/
theorem matrixK9_BC_entry_iff (i : Fin 19) (j : Fin 23)
    (k : Fin certK_9_19_23.toCycleList.length) :
    listGet2D matrixK9_BC i.val j.val = some (k.val + 1) ↔
      s((⟨1, i⟩ : Σ p : Fin 3, TripartitePart 9 19 23 p), ⟨2, j⟩) ∈
        (decodedCycleWalk checkTree_K_9_19_23 k).edgeSet :=
  checkEdgeLabelMatrices_iff_bc checkEdgeLabelMatrices_K_9_19_23 i j k

/-! ### Dihedral Canonicality and Lexicographic Ordering of the 163 Cycles -/

/-- Strict lexicographic order on vertex coordinate pairs `(part, index)`. -/
def VertCoordsLt (u w : ℕ × ℕ) : Prop :=
  u.1 < w.1 ∨ (u.1 = w.1 ∧ u.2 < w.2)

/-- Definitional expansion of `VertCoordsLt`. -/
theorem vertCoordsLt_def (u w : ℕ × ℕ) :
    VertCoordsLt u w = (u.1 < w.1 ∨ (u.1 = w.1 ∧ u.2 < w.2)) := by
  rfl

/-- Logical characterization of `VertCoordsLt`. -/
@[simp, grind =]
theorem vertCoordsLt_iff (u w : ℕ × ℕ) :
    VertCoordsLt u w ↔ u.1 < w.1 ∨ (u.1 = w.1 ∧ u.2 < w.2) := by
  rfl

/-- Strict lexicographic order on $5$-tuples of vertex coordinates `CycleCoords`. -/
def CycleCoordsLt (c d : CycleCoords) : Prop :=
  let (c0, c1, c2, c3, c4) := c
  let (d0, d1, d2, d3, d4) := d
  VertCoordsLt c0 d0 ∨
    (c0 = d0 ∧ (VertCoordsLt c1 d1 ∨
      (c1 = d1 ∧ (VertCoordsLt c2 d2 ∨
        (c2 = d2 ∧ (VertCoordsLt c3 d3 ∨
          (c3 = d3 ∧ VertCoordsLt c4 d4)))))))

/-- Definitional expansion of `CycleCoordsLt`. -/
theorem cycleCoordsLt_def (c d : CycleCoords) :
    CycleCoordsLt c d =
      (let (c0, c1, c2, c3, c4) := c
       let (d0, d1, d2, d3, d4) := d
       VertCoordsLt c0 d0 ∨
         (c0 = d0 ∧ (VertCoordsLt c1 d1 ∨
           (c1 = d1 ∧ (VertCoordsLt c2 d2 ∨
             (c2 = d2 ∧ (VertCoordsLt c3 d3 ∨
               (c3 = d3 ∧ VertCoordsLt c4 d4)))))))) := by
  rfl

/-- Logical characterization of `CycleCoordsLt`. -/
@[simp, grind =]
theorem cycleCoordsLt_iff (c d : CycleCoords) :
    CycleCoordsLt c d ↔
      VertCoordsLt c.1 d.1 ∨
        (c.1 = d.1 ∧ (VertCoordsLt c.2.1 d.2.1 ∨
          (c.2.1 = d.2.1 ∧ (VertCoordsLt c.2.2.1 d.2.2.1 ∨
            (c.2.2.1 = d.2.2.1 ∧ (VertCoordsLt c.2.2.2.1 d.2.2.2.1 ∨
              (c.2.2.2.1 = d.2.2.2.1 ∧ VertCoordsLt c.2.2.2.2 d.2.2.2.2))))))) := by
  rfl

/-- Reflexive-closure lexicographic order on `CycleCoords`. -/
def CycleCoordsLe (c d : CycleCoords) : Prop :=
  c = d ∨ CycleCoordsLt c d

/-- Definitional expansion of `CycleCoordsLe`. -/
theorem cycleCoordsLe_def (c d : CycleCoords) :
    CycleCoordsLe c d = (c = d ∨ CycleCoordsLt c d) := by
  rfl

/-- Logical characterization of `CycleCoordsLe`. -/
@[simp, grind =]
theorem cycleCoordsLe_iff (c d : CycleCoords) :
    CycleCoordsLe c d ↔ c = d ∨ CycleCoordsLt c d := by
  rfl

/-- All ten dihedral representatives ($5$ rotations and $5$ reversals) of a $5$-cycle coordinate
tuple `c`. -/
def dihedralCycleCoords (c : CycleCoords) : List CycleCoords :=
  let (v0, v1, v2, v3, v4) := c
  [(v0, v1, v2, v3, v4),
   (v1, v2, v3, v4, v0),
   (v2, v3, v4, v0, v1),
   (v3, v4, v0, v1, v2),
   (v4, v0, v1, v2, v3),
   (v0, v4, v3, v2, v1),
   (v1, v0, v4, v3, v2),
   (v2, v1, v0, v4, v3),
   (v3, v2, v1, v0, v4),
   (v4, v3, v2, v1, v0)]

/-- Definitional expansion of `dihedralCycleCoords`. -/
theorem dihedralCycleCoords_def :
    dihedralCycleCoords = fun (v0, v1, v2, v3, v4) ↦
      [(v0, v1, v2, v3, v4), (v1, v2, v3, v4, v0), (v2, v3, v4, v0, v1),
       (v3, v4, v0, v1, v2), (v4, v0, v1, v2, v3), (v0, v4, v3, v2, v1),
       (v1, v0, v4, v3, v2), (v2, v1, v0, v4, v3), (v3, v2, v1, v0, v4),
       (v4, v3, v2, v1, v0)] := by
  rfl

/-- Pointwise evaluation of `dihedralCycleCoords`. -/
@[simp]
theorem dihedralCycleCoords_apply (c : CycleCoords) :
    dihedralCycleCoords c =
      [(c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2),
       (c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, c.1),
       (c.2.2.1, c.2.2.2.1, c.2.2.2.2, c.1, c.2.1),
       (c.2.2.2.1, c.2.2.2.2, c.1, c.2.1, c.2.2.1),
       (c.2.2.2.2, c.1, c.2.1, c.2.2.1, c.2.2.2.1),
       (c.1, c.2.2.2.2, c.2.2.2.1, c.2.2.1, c.2.1),
       (c.2.1, c.1, c.2.2.2.2, c.2.2.2.1, c.2.2.1),
       (c.2.2.1, c.2.1, c.1, c.2.2.2.2, c.2.2.2.1),
       (c.2.2.2.1, c.2.2.1, c.2.1, c.1, c.2.2.2.2),
       (c.2.2.2.2, c.2.2.2.1, c.2.2.1, c.2.1, c.1)] := by
  rfl

private def decideVertLt (u w : ℕ × ℕ) : Bool :=
  decide (u.1 < w.1) || (u.1 == w.1 && decide (u.2 < w.2))

private lemma decideVertLt_iff (u w : ℕ × ℕ) :
    decideVertLt u w = true ↔ VertCoordsLt u w := by
  simp [decideVertLt, VertCoordsLt]

private lemma vertCoordsLt_trans {a b c : ℕ × ℕ}
    (hab : VertCoordsLt a b) (hbc : VertCoordsLt b c) : VertCoordsLt a c := by
  rw [vertCoordsLt_iff] at hab hbc ⊢
  omega

private def decideCycleLt (c d : CycleCoords) : Bool :=
  let (c0, c1, c2, c3, c4) := c
  let (d0, d1, d2, d3, d4) := d
  decideVertLt c0 d0 ||
    (c0 == d0 && (decideVertLt c1 d1 ||
      (c1 == d1 && (decideVertLt c2 d2 ||
        (c2 == d2 && (decideVertLt c3 d3 ||
          (c3 == d3 && decideVertLt c4 d4)))))))

private lemma decideCycleLt_iff (c d : CycleCoords) :
    decideCycleLt c d = true ↔ CycleCoordsLt c d := by
  rcases c with ⟨c0, c1, c2, c3, c4⟩
  rcases d with ⟨d0, d1, d2, d3, d4⟩
  simp [decideCycleLt, CycleCoordsLt, decideVertLt_iff]

private def decideCycleLe (c d : CycleCoords) : Bool :=
  (c == d) || decideCycleLt c d

private lemma decideCycleLe_iff (c d : CycleCoords) :
    decideCycleLe c d = true ↔ CycleCoordsLe c d := by
  simp [decideCycleLe, CycleCoordsLe, decideCycleLt_iff]

private lemma vert_lex_trans {a b c : ℕ × ℕ} {P Q R : Prop} (hPQR : P → Q → R)
    (h1 : VertCoordsLt a b ∨ (a = b ∧ P)) (h2 : VertCoordsLt b c ∨ (b = c ∧ Q)) :
    VertCoordsLt a c ∨ (a = c ∧ R) := by
  rcases h1 with hab | ⟨rfl, hP⟩ <;> rcases h2 with hbc | ⟨rfl, hQ⟩
  · exact Or.inl (vertCoordsLt_trans hab hbc)
  · exact Or.inl hab
  · exact Or.inl hbc
  · exact Or.inr ⟨rfl, hPQR hP hQ⟩

private lemma cycleCoordsLt_trans {a b c : CycleCoords}
    (hab : CycleCoordsLt a b) (hbc : CycleCoordsLt b c) : CycleCoordsLt a c := by
  rw [cycleCoordsLt_iff] at hab hbc ⊢
  refine vert_lex_trans (fun h1 g1 ↦ ?_) hab hbc
  refine vert_lex_trans (fun h2 g2 ↦ ?_) h1 g1
  refine vert_lex_trans (fun h3 g3 ↦ ?_) h2 g2
  exact vert_lex_trans (fun h4 g4 ↦ vertCoordsLt_trans h4 g4) h3 g3

private def lastOr (d : CycleCoords) : List CycleCoords → CycleCoords
  | [] => d
  | x :: xs => lastOr x xs

private lemma lastOr_append :
    ∀ (cs1 cs2 : List CycleCoords) (d : CycleCoords),
      lastOr d (cs1 ++ cs2) = lastOr (lastOr d cs1) cs2
  | [], _, _ => rfl
  | x :: xs, cs2, _ => lastOr_append xs cs2 x

private def checkChainFrom (prev : CycleCoords) : List CycleCoords → Bool
  | [] => true
  | x :: xs => decideCycleLt prev x && checkChainFrom x xs

private lemma checkChainFrom_append :
    ∀ (cs1 cs2 : List CycleCoords) (prev : CycleCoords),
      checkChainFrom prev (cs1 ++ cs2) =
        (checkChainFrom prev cs1 && checkChainFrom (lastOr prev cs1) cs2)
  | [], _, _ => by simp [checkChainFrom, lastOr]
  | x :: xs, cs2, _ => by
    simp only [List.cons_append, checkChainFrom, lastOr,
      checkChainFrom_append xs cs2 x, Bool.and_assoc]

private lemma lt_of_checkChainFrom :
    ∀ {cs : List CycleCoords} {prev : CycleCoords},
      checkChainFrom prev cs = true →
        ∀ {k : ℕ} (hk : k < cs.length), CycleCoordsLt prev cs[k]
  | [], _, _, _, hk => by simp at hk
  | _ :: _, _, h, 0, _ => by
    dsimp only [checkChainFrom] at h
    rw [Bool.and_eq_true, decideCycleLt_iff] at h
    exact h.1
  | _ :: _, _, h, k + 1, hk => by
    dsimp only [checkChainFrom] at h
    rw [Bool.and_eq_true, decideCycleLt_iff] at h
    exact cycleCoordsLt_trans h.1 (lt_of_checkChainFrom h.2 (Nat.lt_of_succ_lt_succ hk))

private lemma pairwise_lt_of_checkChainFrom :
    ∀ {cs : List CycleCoords} {prev : CycleCoords},
      checkChainFrom prev cs = true →
        ∀ {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length), i < j →
          CycleCoordsLt cs[i] cs[j]
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, _, _, 0, _, _, hij => by omega
  | _ :: _, _, h, 0, j + 1, _, hj, _ => by
    dsimp only [checkChainFrom] at h
    rw [Bool.and_eq_true] at h
    exact lt_of_checkChainFrom h.2 (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, h, i + 1, j + 1, hi, hj, hij => by
    dsimp only [checkChainFrom] at h
    rw [Bool.and_eq_true] at h
    exact pairwise_lt_of_checkChainFrom h.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private def isDihedralCanonical (c : CycleCoords) : Bool :=
  (dihedralCycleCoords c).all (decideCycleLe c)

private lemma dihedral_q0 : certK9_q0.toCycleList.all isDihedralCanonical = true := by rfl

private lemma dihedral_q1 : certK9_q1.toCycleList.all isDihedralCanonical = true := by rfl

private lemma dihedral_q2 : certK9_q2.toCycleList.all isDihedralCanonical = true := by rfl

private lemma dihedral_q3 : certK9_q3.toCycleList.all isDihedralCanonical = true := by rfl

/-- Every cycle in `certK_9_19_23.toCycleList` is dihedral-canonical: it is lexicographically
less than or equal to each of its $10$ rotations and reversals. -/
theorem certK_9_19_23_dihedral_canonical :
    ∀ c ∈ certK_9_19_23.toCycleList, ∀ d ∈ dihedralCycleCoords c, CycleCoordsLe c d := by
  have hb : certK_9_19_23.toCycleList.all isDihedralCanonical = true := by
    change ((certK9_q0.toCycleList ++ certK9_q1.toCycleList) ++
      (certK9_q2.toCycleList ++ certK9_q3.toCycleList)).all isDihedralCanonical = true
    simp [List.all_append, dihedral_q0, dihedral_q1, dihedral_q2, dihedral_q3]
  rw [List.all_eq_true] at hb
  intro c hc d hd
  have hbc := hb c hc
  dsimp only [isDihedralCanonical] at hbc
  rw [List.all_eq_true] at hbc
  exact (decideCycleLe_iff c d).mp (hbc d hd)

private def sentinelZeroCoords : CycleCoords :=
  ((0, 0), (0, 0), (0, 0), (0, 0), (0, 0))

private def lastCoordsQ0 : CycleCoords :=
  ((0, 2), (1, 0), (2, 14), (1, 1), (2, 5))

private def lastCoordsQ1 : CycleCoords :=
  ((0, 4), (1, 5), (2, 17), (1, 6), (2, 16))

private def lastCoordsQ2 : CycleCoords :=
  ((0, 6), (1, 15), (2, 10), (1, 2), (2, 9))

private lemma lastOr_q0 :
    lastOr sentinelZeroCoords certK9_q0.toCycleList = lastCoordsQ0 := by rfl

private lemma lastOr_q1 :
    lastOr lastCoordsQ0 certK9_q1.toCycleList = lastCoordsQ1 := by rfl

private lemma lastOr_q2 :
    lastOr lastCoordsQ1 certK9_q2.toCycleList = lastCoordsQ2 := by rfl

private lemma sorted_q0 :
    checkChainFrom sentinelZeroCoords certK9_q0.toCycleList = true := by rfl

private lemma sorted_q1 :
    checkChainFrom lastCoordsQ0 certK9_q1.toCycleList = true := by rfl

private lemma sorted_q2 :
    checkChainFrom lastCoordsQ1 certK9_q2.toCycleList = true := by rfl

private lemma sorted_q3 :
    checkChainFrom lastCoordsQ2 certK9_q3.toCycleList = true := by rfl

/-- The $163$ cycles in `certK_9_19_23.toCycleList` are strictly sorted in lexicographic order. -/
theorem certK_9_19_23_lex_sorted (i j : ℕ)
    (hi : i < certK_9_19_23.toCycleList.length) (hj : j < certK_9_19_23.toCycleList.length)
    (hij : i < j) :
    CycleCoordsLt certK_9_19_23.toCycleList[i] certK_9_19_23.toCycleList[j] := by
  have hchain : checkChainFrom sentinelZeroCoords certK_9_19_23.toCycleList = true := by
    change checkChainFrom sentinelZeroCoords
      ((certK9_q0.toCycleList ++ certK9_q1.toCycleList) ++
        (certK9_q2.toCycleList ++ certK9_q3.toCycleList)) = true
    rw [checkChainFrom_append, lastOr_append, lastOr_q0, lastOr_q1,
      checkChainFrom_append, lastOr_q0, checkChainFrom_append, lastOr_q2,
      sorted_q0, sorted_q1, sorted_q2, sorted_q3]
    rfl
  exact pairwise_lt_of_checkChainFrom hchain hi hj hij

/-! ### Decomposition Existence and Forced Singleton Counts for $K_{9, 19, 23}$ -/

/-- Explicit verified $5$-cycle decomposition of the complete tripartite graph
$K_{9, 19, 23}$. -/
theorem hasFiveCycleDecomposition_K_9_19_23 :
    HasFiveCycleDecomposition (completeTripartiteGraph 9 19 23) :=
  hasFiveCycleDecomposition_of_checkTree checkTree_K_9_19_23

/-- Complete decomposition and singleton-count theorem for $K_{9, 19, 23}$: there exists an
indexed $163$-cycle decomposition of `completeTripartiteGraph 9 19 23` ($815$ edges) whose
singleton-part counts are `(x_A, x_B, x_C) = (137, 22, 4)`. -/
theorem k9_19_23_decomp_counts :
    ∃ (u : Fin 163 → Σ i : Fin 3, TripartitePart 9 19 23 i)
      (c : ∀ idx, (completeTripartiteGraph 9 19 23).Walk (u idx) (u idx)),
      IsFiveCycleDecomp (completeTripartiteGraph 9 19 23) u c ∧
        #(completeTripartiteGraph 9 19 23).edgeFinset = 815 ∧
        decompCountA c = 137 ∧
        decompCountB c = 22 ∧
        decompCountC c = 4 := by
  have hex : ∃ (n : ℕ) (_ : n = 163)
      (u : Fin n → Σ i : Fin 3, TripartitePart 9 19 23 i)
      (c : ∀ idx, (completeTripartiteGraph 9 19 23).Walk (u idx) (u idx)),
      IsFiveCycleDecomp (completeTripartiteGraph 9 19 23) u c :=
    ⟨_, certK_9_19_23_cycles_length, decodedCycleBase checkTree_K_9_19_23,
      decodedCycleWalk checkTree_K_9_19_23,
      isFiveCycleDecomp_of_checkTree checkTree_K_9_19_23⟩
  rcases hex with ⟨_, rfl, u, c, hc⟩
  have hcard : #(completeTripartiteGraph 9 19 23).edgeFinset = 815 := by
    rw [card_edgeFinset_completeTripartiteGraph]
  have hA : (decompCountA c : ℤ) = forcedSingletonA 9 19 23 :=
    decompCountA_eq_forcedSingletonA hc
  have hB : (decompCountB c : ℤ) = forcedSingletonB 9 19 23 :=
    decompCountB_eq_forcedSingletonB hc
  have hC : (decompCountC c : ℤ) = forcedSingletonC 9 19 23 :=
    decompCountC_eq_forcedSingletonC hc
  rw [forcedSingletonA_def] at hA
  rw [forcedSingletonB_def] at hB
  rw [forcedSingletonC_def] at hC
  exact ⟨u, c, hc, hcard, by omega, by omega, by omega⟩

end Papers.arxiv_2608_17227
