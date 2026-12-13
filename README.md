# InverseProblemsLean

[![Build](https://github.com/Yanbo-Wang-SH/InverseProblemsLean/actions/workflows/build.yml/badge.svg)](https://github.com/Yanbo-Wang-SH/InverseProblemsLean/actions/workflows/build.yml)

A Lean 4 + Mathlib library of general-purpose analysis for **inverse problems**, especially
for fractional evolution equations, wave and Helmholtz equations, and high-frequency (ray-based) problems.

The library was written while formalizing about ten research papers on inverse problems. This
repository collects the parts that do not depend on any particular paper, so that they can be reused:
complex analysis and Mittag-Leffler functions, fractional calculus, ODE flows and ray geometry,
elliptic and Helmholtz PDE, unique continuation, wave parametrices, harmonic analysis, and
verified interval arithmetic.

* 187 files, about 36,500 lines.
* No `sorry`, no custom `axiom`: every result depends only on the standard axioms of Lean and Mathlib
  (`propext`, `Classical.choice`, `Quot.sound`).
* Every push is built from scratch by GitHub Actions (see the badge above).

## Contents

| Directory | Topic | Main results (Lean names in bold) |
|---|---|---|
| `Fractional/` | Mittag-Leffler functions and fractional calculus | `mittagLeffler α β z` (entire); Laplace transform `s^{α−β}/(s^α − λ)` on sectors; Riemann–Liouville integral (semigroup), Caputo derivative, fractional integration by parts; fractional Grönwall, Volterra uniqueness, Duhamel formula, modal solutions; energy inequality, M-Wright representation |
| `Hankel/` | Contour integrals and Mittag-Leffler asymptotics | rectangular contours and residues; Hankel formula for `1/Γ`; Hankel representation of `E_α` and its collapsed form; Pollard representation and complete monotonicity of `E_β(−t)`; positivity of `E_{a,b}(−t)`; sector decay and the asymptotic expansion of `E_α` with explicit remainder; Mellin transform of `E_α(−v)` and a Mellin–Plancherel identity |
| `Complex/` | Complex analysis | two-constants theorem on strips (Hadamard three lines with an explicit conformal chain); Painlevé removability across a line and Schwarz reflection; boundary uniqueness from `L¹` boundary values |
| `ODE/` | Ordinary differential equations | global existence (Banach fixed point with Bielecki weight); flows: `C¹` and `C^k` dependence on initial data and parameters (**`flow_contDiff`**, **`flow_param_contDiff`**), variational equation, quantitative second-order remainders; continuous and Lipschitz dependence on the vector field; shooting; Liouville formula and transport (flux conservation); local inverse is `C^n` |
| `Travel/` | Rays and travel times (geometric optics) | ray Hamiltonian system for a refractive index `n`, conservation of `H`; Gauss lemma; point-source travel time solves the eikonal equation `|∇Γ| = n` (**`eikonal`**), rays minimize travel time (**`ray_min`**, calibration); **first variation of travel time = X-ray transform** (**`travel_time_deriv`**) and second-order remainder; continuity of rays in the medium; two-point travel time is jointly `C³`; mixed Hessian of the two-point travel time; non-trapping estimates; straight rays |
| `PDE/` | Elliptic, Helmholtz and unique continuation | product and chain rules for the Laplacian; divergence theorem on balls and annuli, Green identities, Green representation formula and mean value property (3D); `H¹₀` weak solutions, Poincaré inequality, Lax–Milgram for Poisson-type problems; Helmholtz fundamental solution, representation formula, volume potential and Sommerfeld radiation condition; Morawetz identity and a resolvent estimate for non-trapping media (**`resolvent_estimate`**); WKB identity and transport hierarchy; non-stationary phase with explicit constants; **Carleman estimate** and **unique continuation for second-order operators with real coefficients** (Hörmander, Thm 28.3.4; **`unique_cont`**) |
| `FIO/` | Wave parametrix (Fourier integral operators) | Fourier transform on `ℝ^m`, dyadic cut-offs, oscillatory integral bounds; Hamilton flow and the phase function `φ₁` (eikonal equation for `−div(a∇·)`); transport hierarchy and WKB remainder; homogeneous symbols and symbol estimates; non-stationary phase with parameters, Duhamel formula |
| `LinAlg/` | Linear algebra and calculus | Jacobi formula for `d/dt log|det M(t)|`; quantitative inverse function theorem; Finsler's lemma; differentiation of parameter integrals; uniform second-order Taylor remainders |
| `Cert/` | Verified interval arithmetic | rational interval arithmetic for `exp`, complex `exp`, `log`, `Γ` with proofs of enclosure; **2D Krawczyk theorem** (existence and uniqueness of a zero in a box) and its Jacobian version; certificates are checked by the kernel with `decide +kernel` (no `native_decide`) |
| `Topology/` | Topology | 2D Poincaré–Miranda theorem; homotopy invariance of the winding number |
| root | Harmonic analysis and operators | Plancherel on `L¹ ∩ L²`, Fourier uniqueness; Ingham–Haraux type estimates and Riesz families; uniqueness of almost-periodic (Bohr) coefficients; Hilbert–Schmidt operators are compact; compact perturbation + injectivity ⇒ bounded below; Bessel/Riesz synthesis operators; Gagliardo–Nirenberg on `[0,1]`; Sobolev–Slobodeckij seminorms and fractional interpolation; Volterra equations (existence, Neumann series); partial fraction uniqueness; Γ on vertical lines; Abel integral and the **Herglotz–Wiechert formula**; uniqueness for series `Σ bₙ E_α(−aₙ t^α)` |

## Using the library

Lean `v4.37.0-rc2` (file `lean-toolchain`), Mathlib commit `8b238bd1bd610faa53265b8205effbfe1c7662e2`
(pinned in `lake-manifest.json`).

To use it in your own Lake project, add to `lakefile.toml`

```toml
[[require]]
name = "InverseProblemsLean"
git = "https://github.com/Yanbo-Wang-SH/InverseProblemsLean"
rev = "main"
```

and use the same Lean and Mathlib versions. Then `import InverseProblemsLean` (everything) or a
single file, e.g. `import InverseProblemsLean.ODE.Ck`.

To build this repository:

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake exe cache get     # precompiled Mathlib (about 5 GB)
lake build
```

## Papers

The library grew out of the Lean formalizations of the following papers (links are added as the papers appear):

* M. Yamamoto, S.-E. Chorfi, Y. Wang, D. Liao, *Zeros of Mittag-Leffler functions and exceptional orders for backward problems of time-fractional Schrödinger equations*. Formalization: [ML-zeros-lean](https://github.com/Yanbo-Wang-SH/ML-zeros-lean).

## Citation

See `CITATION.cff` or the "Cite this repository" button on GitHub.

## License

Apache License 2.0 (the same as Mathlib). See `LICENSE`.
