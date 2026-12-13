# Joint Algebraic Independence of π, log 2, Catalan's Constant, and Gieseking's Constant (Figure-Eight Knot Hyperbolic Volume)

**Authors:** 0xOsprey, Antigravity (built on `openai/math` commit `0a7d702` and `0xOsprey/catalan-transcendence`)

## Overview

We give a machine-checked **Lean `v4.34.1`** proof that

$$
\{\pi,\; \log 2,\; G,\; \mathrm{Cl}_2(\pi/3)\}
$$

are **algebraically independent over** $`\overline{\mathbb{Q}}`$, where:

- $`G = L(2, \chi_{-4}) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)^2}`$ is **Catalan's constant**,
- $`\mathrm{Cl}_2(\pi/3) = \sum_{n=1}^{\infty} \frac{\sin(n\pi/3)}{n^2} = \frac{3\sqrt{3}}{4} L(2, \chi_{-3})`$ is **Gieseking's constant**, and
- $`V_{4_1} = 2\,\mathrm{Cl}_2(\pi/3) = \frac{3\sqrt{3}}{2} L(2, \chi_{-3})`$ is the **hyperbolic volume of the figure-eight knot complement** $`S^3 \setminus K_{4_1}`$ (and twice the volume of the ideal regular hyperbolic tetrahedron).

In particular:
1. $`\pi, \log 2, L(2,\chi_{-4}), L(2,\chi_{-3})`$ are algebraically independent over $`\overline{\mathbb{Q}}`$;
2. $`\pi, \log 2, G, V_{4_1}`$ are algebraically independent over $`\overline{\mathbb{Q}}`$;
3. $`G`$ and $`\mathrm{Cl}_2(\pi/3)`$ are algebraically independent over $`\mathbb{Q}`$, and both $`G / \mathrm{Cl}_2(\pi/3)`$ and $`G + \mathrm{Cl}_2(\pi/3)`$ are transcendental over $`\mathbb{Q}`$.

## Key Architecture

1. **Gieseking single-constant module (`lean/Gieseking/`, 6,209 lines):**
   Uses the open path $`-1 \to e^{\pi i / 3}`$ in $`\mathbb{P}^1_{K_0} \setminus \{0, 1, \infty\}`$ over $`K_0 = \mathbb{Q}(i, \zeta_9) = \mathbb{Q}(\zeta_{36})`$, switching to prime $`p = 3`$ and an explicit degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ Heisenberg cover with local non-cube certificates mod 109 and mod 541.
2. **Joint Cyclotomic Kummer Separation (`lean/Joint/JointKummer.lean`, 903 lines):**
   Constructs two global Galois automorphisms $`\sigma_1, \sigma_2 \in \mathrm{Gal}(\mathbb{C}/\mathbb{Q})`$ that both fix $`K_0`$, $`\mu_{3^\infty}`$, $`2^{1/3^\infty}`$, and $`(1-i)^{1/3^\infty}`$ while acting anti-diagonally modulo cubes on the Catalan and Gieseking Heisenberg branch fibers $`\alpha_{\mathrm{Cat}} = (1 + i\zeta_3)/(1 + i\zeta_3^2)`$ and $`\alpha_{\mathrm{Gies}} = (1 + \zeta_9^5)/(1 + \zeta_9^8)`$, proved via finite-field `decide` splitting witnesses:
   - $`p = 2917`$: $`\alpha_{\mathrm{Cat}}`$ is a cube, $`\alpha_{\mathrm{Gies}}`$ is not a cube;
   - $`p = 3889`$: $`\alpha_{\mathrm{Gies}}`$ is a cube, $`\alpha_{\mathrm{Cat}}`$ is not a cube.
3. **Full-Rank 2×2 Mod-3 Cocycle Determinant (`lean/Joint/JointCocycle.lean`, 2,195 lines):**
   Computes the weight-2 3-adic Heisenberg cocycles $`(c_{\mathrm{Cat}}(\sigma_j), c_{\mathrm{Gies}}(\sigma_j))`$ and proves $`\det \equiv c_{\mathrm{Cat}}(\sigma_2) c_{\mathrm{Gies}}(\sigma_1) \not\equiv 0 \pmod{3}`$, so `det_lam ≠ 0`.
4. **Block-Sum `Drive.Vertex` & 2D Zariski Elimination (`lean/Joint/JointMain.lean`, 899 lines):**
   Assembles the block-sum vertex $`V_{\mathrm{joint}} = (\mathrm{Catalan.V.baseChange}\; h) \oplus \mathrm{Gieseking.V}`$, applies `LoopD.DQual.assembled` across $`\sigma_1^{k_1}\sigma_2^{k_2}`$, and interpolates any vanishing polynomial from a full-rank 2D lattice in $`\mathbb{C}^2`$ to all of $`\mathbb{C}^2`$, descending to $`\overline{\mathbb{Q}}`$ via `Gieseking.algebraicIndependent_K0_pi_log2`.

## Verification Status

- **Lean `v4.34.1` build:** All modules compile cleanly (`OAI.NumberTheory.Transcendence.Joint.JointMain`, `9,793` jobs, exit code `0`, `0` `sorry`s, `0` custom axioms).
- **`#print axioms`:** All 6 exported theorems in `JointMain` and all 4 in `Gieseking.Main` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Standalone Python checks:** Both `verify/verify_gieseking_proof.py` and `verify/verify_joint_proof.py` pass (`EXIT 0`).
