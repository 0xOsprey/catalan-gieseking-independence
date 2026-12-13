# Joint Algebraic Independence of π, log 2, Catalan's Constant, and Gieseking's Constant (Lean 4)

A machine-verified Lean 4 (`v4.34.1`) proof that **π, log 2, Catalan's constant** $`G = L(2, \chi_{-4})`$, **and Gieseking's constant** $`\mathrm{Cl}_2(\pi/3) = \frac{3\sqrt{3}}{4} L(2, \chi_{-3})`$ **are algebraically independent over** $`\overline{\mathbb{Q}}`$ — together with the **hyperbolic volume of the figure-eight knot complement** $`2\,\mathrm{Cl}_2(\pi/3)`$, the transcendence of $`G / \mathrm{Cl}_2(\pi/3)`$ and $`G + \mathrm{Cl}_2(\pi/3)`$, and the standalone algebraic independence of $`\{\pi, \log 2, \mathrm{Cl}_2(\pi/3)\}`$ and $`\{\pi, \log 2, L(2, \chi_{-3})\}`$.

Built on OpenAI's December 12, 2026 [`openai/math`](https://github.com/openai/math) library (commit [`0a7d702`](https://github.com/openai/math/tree/0a7d702)) and extending [`0xOsprey/catalan-transcendence`](https://github.com/0xOsprey/catalan-transcendence). Created by **0xOsprey** and **Antigravity**.

📄 **[Full Paper (PDF)](paper/catalan_gieseking_independence.pdf)** · 🔍 **[Independent & Upstream Audit](AUDIT.md)** · 🖼️ **[Proof Architecture Diagram](docs/proof_architecture.svg)**

![Joint Proof Architecture](docs/proof_architecture.svg)

---

## Verified Main Theorems

### 1. Joint 4-Constant Algebraic Independence & Figure-Eight Volume

In [`lean/Joint/JointMain.lean`](lean/Joint/JointMain.lean), under the namespace `OAI.NumberTheory.Transcendence.Joint`:

```lean
def figureEightVolume : ℝ := 2 * Gieseking.giesekingConstant

theorem figureEightVolume_eq :
    figureEightVolume = (3 * Real.sqrt 3 / 2) * Gieseking.dirichletL2Chi3

theorem algebraicIndependent_pi_log2_catalan_gieseking :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.giesekingConstant : ℂ)]

theorem algebraicIndependent_pi_log2_L2Chi4_L2Chi3 :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.dirichletL2Chi3 : ℂ)]

theorem algebraicIndependent_catalan_gieseking :
    AlgebraicIndependent ℚ
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]

theorem algebraicIndependent_pi_log2_catalan_figureEightVolume :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (figureEightVolume : ℂ)]

theorem catalan_div_gieseking_transcendental :
    Transcendental ℚ (Catalan.catalanConstant / Gieseking.giesekingConstant)

theorem catalan_add_gieseking_transcendental :
    Transcendental ℚ (Catalan.catalanConstant + Gieseking.giesekingConstant)
```

### 2. Gieseking's Constant Cl₂(π/3) & L(2, χ₋₃)

In [`lean/Gieseking/Main.lean`](lean/Gieseking/Main.lean), under the namespace `OAI.NumberTheory.Transcendence.Gieseking`:

```lean
theorem algebraicIndependent_pi_log2_gieseking :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (giesekingConstant : ℂ)]

theorem algebraicIndependent_pi_log2_dirichletL2Chi3 :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (dirichletL2Chi3 : ℂ)]

theorem giesekingConstant_transcendental :
    Transcendental ℚ giesekingConstant

theorem dirichletL2Chi3_transcendental :
    Transcendental ℚ dirichletL2Chi3
```

where [`lean/Catalan/Integrals.lean`](lean/Catalan/Integrals.lean) and [`lean/Gieseking/Integrals.lean`](lean/Gieseking/Integrals.lean) define the constants directly from their classical infinite series (with `giesekingConstant_eq : giesekingConstant = (3 * Real.sqrt 3 / 4) * dirichletL2Chi3`):

```lean
def Catalan.catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

def Gieseking.giesekingConstant : ℝ :=
  ∑' n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / 3) / ((n + 1 : ℕ) : ℝ) ^ 2

def Gieseking.dirichletL2Chi3 : ℝ :=
  ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2)
```

---

## Kernel Axiom Verification (`#print axioms`)

All modules compile cleanly on Lean `v4.34.1` (**`9,793` Lake build jobs**, exit code `0`, **0 `sorry`s**, **0 custom axioms**, **15,392 total lines** across 13 Lean 4 modules). Every exported theorem depends strictly on Lean's three standard axioms:

```text
'OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_catalan_gieseking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_L2Chi4_L2Chi3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_catalan_gieseking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_catalan_figureEightVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Joint.catalan_div_gieseking_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Joint.catalan_add_gieseking_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Gieseking.algebraicIndependent_pi_log2_gieseking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Gieseking.algebraicIndependent_pi_log2_dirichletL2Chi3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Gieseking.giesekingConstant_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Gieseking.dirichletL2Chi3_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## Proof Overview & Attribution

### 1. Imported from `openai/math` (`0a7d702`)
- The Galois-orbit transport engine on $`\mathbb{P}^1_K \setminus \{0, 1, \infty\}`$: `LoopD.DQual.assembled`, `CoverReadyQual.assembled`, `CurveTopo.assembled`, `Perfect.assembled`, `FreeLine.assembled`, and `ProGalois.assembled`.
- Base independence for $`\pi`$ and prime logarithms: `MixedTate.algebraicIndependent_pi_primeLogs`.
- Étale / Kummer / p-adic primitives: `poleLine`, `poleDlog`, `poleHolonomy`, `FinEt`, `EtRoot`, `galRes_surjective`, and `Arith.Local.stdEmbInt`.

### 2. Vendored from `0xOsprey/catalan-transcendence` (`lean/Catalan/`, 5,186 lines)
- Included verbatim so reproduction on `openai/math` `0a7d702` is self-contained: the Catalan period comparison along $`-1 \to i`$, Kummer reduction mod 109, and degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ Heisenberg cover (`Catalan.Main`).

### 3. Newly Constructed Here (`lean/Gieseking/` 6,209 lines + `lean/Joint/` 3,997 lines)
Proving transcendence of $`G`$ and $`\mathrm{Cl}_2(\pi/3)`$ individually still leaves open whether they satisfy a hidden algebraic relation over $`\overline{\mathbb{Q}}[\pi, \log 2]`$. We rule out all such relations simultaneously via four steps:

1. **Gieseking Period & Heisenberg Cover (`lean/Gieseking/`):** Working over $`K_0 = \mathbb{Q}(i, \zeta_9) = \mathbb{Q}(\zeta_{36})`$ along the open straight path $`-1 \to e^{\pi i / 3}`$ at prime $`p = 3`$, we evaluate the weight $`\le 2`$ comparison matrix in terms of $`\pi`$, $`\log 2`$, and $`\mathrm{Cl}_2(\pi/3) = \frac{3\sqrt{3}}{4} L(2, \chi_{-3})`$, build a degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ Heisenberg cover $`w^3 = \alpha(u) := (1 - \zeta_3 u)/(1 - \zeta_3^2 u)`$, and certify non-cubicity of $`\alpha(-\zeta_9^2)`$ via finite-field arithmetic modulo 109 and 541.
2. **Disjoint Joint Kummer Separation (`lean/Joint/JointKummer.lean`):** We construct two global Galois automorphisms $`\sigma_1, \sigma_2 \in \mathrm{Gal}(\mathbb{C}/K_0)`$ that both fix $`\mu_{3^\infty}`$, $`2^{1/3^\infty}`$, and $`(1-i)^{1/3^\infty}`$ (reducing $`(1-i)^{1/3^n}`$ via $`(1-i)^2 = -2i`$), while separating the Catalan and Gieseking Heisenberg cube-root fibers via explicit `decide` witnesses modulo 2917 ($`\alpha_{\mathrm{Cat}}`$ cube, $`\alpha_{\mathrm{Gies}}`$ non-cube) and modulo 3889 ($`\alpha_{\mathrm{Gies}}`$ cube, $`\alpha_{\mathrm{Cat}}`$ non-cube).
3. **Invertible 2×2 Weight-2 Cocycle Matrix (`lean/Joint/JointCocycle.lean`):** Projecting the 3-adic weight-2 Heisenberg cocycles $`(c_{\mathrm{Cat}}, c_{\mathrm{Gies}})`$ modulo 3 gives an anti-diagonal invertible $`2 \times 2`$ matrix (`det_cocycle_ne_zero`, `det_e3_ne_zero`), ensuring linearly independent shifts of $`\pi^2`$ in the two weight-2 period blocks.
4. **Block-Sum `Drive.Vertex` & 2D Zariski Elimination (`lean/Joint/JointMain.lean`):** Forming $`V_{\mathrm{joint}} = (\mathrm{Catalan.V.baseChange}\; h) \oplus \mathrm{Gieseking.V}`$ (`Drive.Vertex.Ready.sum`, `Groups.continuous_glSum`) and applying `LoopD.DQual.assembled` across $`\sigma_1^{k_1} \sigma_2^{k_2}`$ forces any polynomial relation over $`K_0[\pi, \log 2]`$ to vanish on a full-rank 2D lattice in $`\mathbb{C}^2`$, hence identically on $`\mathbb{C}^2`$, descending via `Gieseking.algebraicIndependent_K0_pi_log2` to full 4-variable algebraic independence over $`\overline{\mathbb{Q}}`$.

---

## Repository Contents

| Path | Lines | Purpose |
| :--- | ---: | :--- |
| [`lean/Catalan/Mod109.lean`](lean/Catalan/Mod109.lean) | 144 | Catalan base field $`\mathbb{Q}(i,\zeta_3)`$, mod 109 checks (vendored verbatim) |
| [`lean/Catalan/Integrals.lean`](lean/Catalan/Integrals.lean) | 712 | Definition of `catalanConstant`, path $`-1 \to i`$, weight $`\le 2`$ integrals (vendored verbatim) |
| [`lean/Catalan/Kummer.lean`](lean/Catalan/Kummer.lean) | 1,538 | Catalan Kummer tower and `exists_catalan_gal` (vendored verbatim) |
| [`lean/Catalan/HeisenbergCover.lean`](lean/Catalan/HeisenbergCover.lean) | 2,275 | Catalan degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ cover & weight-2 cocycle (vendored verbatim) |
| [`lean/Catalan/Main.lean`](lean/Catalan/Main.lean) | 517 | Catalan single-constant independence & transcendence (vendored verbatim) |
| [`lean/Gieseking/Mod109.lean`](lean/Gieseking/Mod109.lean) | 232 | Joint base field $`K_0 = \mathbb{Q}(i, \zeta_9)`$, `dense_K0`, mod 109 / 541 non-cube certificates |
| [`lean/Gieseking/Integrals.lean`](lean/Gieseking/Integrals.lean) | 1,051 | `giesekingConstant`, `dirichletL2Chi3`, `giesekingConstant_eq`, path $`-1 \to e^{\pi i/3}`$ integrals |
| [`lean/Gieseking/Kummer.lean`](lean/Gieseking/Kummer.lean) | 2,044 | 3-group Frattini reduction and `exists_gieseking_gal` |
| [`lean/Gieseking/HeisenbergCover.lean`](lean/Gieseking/HeisenbergCover.lean) | 2,268 | Gieseking degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ cover & `c_cocycle_ne_zero` |
| [`lean/Gieseking/Main.lean`](lean/Gieseking/Main.lean) | 614 | Standalone transcendence & $`\{\pi, \log 2, \mathrm{Cl}_2(\pi/3)\}`$ / $`L(2,\chi_{-3})`$ independence |
| [`lean/Joint/JointKummer.lean`](lean/Joint/JointKummer.lean) | 903 | `hCat_le_Gies`, mod 2917 / 3889 `decide` witnesses, $`(1-i)^{1/3^n}`$ lemma, `exists_joint_gal_{1,2}` |
| [`lean/Joint/JointCocycle.lean`](lean/Joint/JointCocycle.lean) | 2,195 | Simultaneous $`2 \times 2`$ weight-2 Heisenberg cocycles & `det_cocycle_ne_zero` / `det_e3_ne_zero` |
| [`lean/Joint/JointMain.lean`](lean/Joint/JointMain.lean) | 899 | Block-sum vertex `V_joint`, 2D Zariski elimination, `figureEightVolume`, all 6 joint theorems |
| [`paper/catalan_gieseking_independence.pdf`](paper/catalan_gieseking_independence.pdf) | 5 pp. | Compiled publication PDF |
| [`paper/catalan_gieseking_independence.tex`](paper/catalan_gieseking_independence.tex) | 393 | Full LaTeX paper (`amsart`) |
| [`paper/catalan_gieseking_independence.md`](paper/catalan_gieseking_independence.md) | 41 | Concise research summary |
| [`AUDIT.md`](AUDIT.md) | 52 | Red-Team audit & upstream `openai/math` (`0a7d702`) trust-boundary audit |
| [`docs/proof_architecture.svg`](docs/proof_architecture.svg) | — | Vector proof architecture diagram ([2400px PNG](docs/proof_architecture.png)) |
| [`verify/verify_gieseking_proof.py`](verify/verify_gieseking_proof.py) | 432 | Standalone stdlib Python symbolic, mod 109 / 541, quadrature & 7×7 Galois checks |
| [`verify/verify_joint_proof.py`](verify/verify_joint_proof.py) | 240 | Standalone stdlib Python mod 2917 / 3889, $`(1-i)^{1/3^n}`$, 2×2 det & knot volume checks |

---

## Reproducing the Lean 4 Verification

1. Clone `openai/math` at commit `0a7d702` and copy `lean/Catalan`, `lean/Gieseking`, and `lean/Joint` into `lean/OAI/NumberTheory/Transcendence/`:

```bash
git clone https://github.com/openai/math.git
cd math
git checkout 0a7d702
cp -r /path/to/catalan-gieseking-independence/lean/Catalan lean/OAI/NumberTheory/Transcendence/Catalan
cp -r /path/to/catalan-gieseking-independence/lean/Gieseking lean/OAI/NumberTheory/Transcendence/Gieseking
cp -r /path/to/catalan-gieseking-independence/lean/Joint lean/OAI/NumberTheory/Transcendence/Joint
```

2. Build the target modules (Lean `v4.34.1`, requires ~16–32 GB RAM for the Mathlib/`openai/math` `.olean` cache or prebuilt cache via `lake exe cache get`):

```bash
cd lean
lake build OAI.NumberTheory.Transcendence.Joint.JointMain
```

3. Verify standard axioms only:

```bash
lake env lean --stdin <<'EOF'
import OAI.NumberTheory.Transcendence.Joint.JointMain

#print axioms OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_catalan_gieseking
#print axioms OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_L2Chi4_L2Chi3
#print axioms OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_catalan_gieseking
#print axioms OAI.NumberTheory.Transcendence.Joint.algebraicIndependent_pi_log2_catalan_figureEightVolume
#print axioms OAI.NumberTheory.Transcendence.Joint.catalan_div_gieseking_transcendental
#print axioms OAI.NumberTheory.Transcendence.Joint.catalan_add_gieseking_transcendental
EOF
```

4. Optionally run both standalone Python cross-check scripts (zero third-party dependencies):

```bash
python3 verify/verify_gieseking_proof.py
python3 verify/verify_joint_proof.py
```
