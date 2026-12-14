# Reachability in Fixed-Dimensional Branching VASS

## Repository maintainer

[Bo Fu](https://mosms.github.io/) · BASICS, Shanghai Jiao Tong University

## Overview

We settle the complexity of reachability in branching VASS as **Ackermann-complete**. Our main result is an $\mathsf{F}_{2d-1}$ upper bound for reachability in branching VASS for each fixed dimension $d \ge 2$, under binary encoding. The Ackermann lower bound follows from VASS reachability, which is already Ackermann-complete [[CO21](https://arxiv.org/abs/2104.13866), [Ler21](https://arxiv.org/abs/2104.12695)].

The upper bound is also formalized in Lean.

## Repository layout

```text
.
├── README.md
├── .gitignore
├── .github/
│   ├── ots/                       OpenTimestamps scripts and instructions
│   └── workflows/
│       └── timestamp-push.yml
├── lean/
│   ├── ReachabilityTime.lean      Main theorem
│   ├── ReachabilityBoxBound.lean  Explicit time bound
│   ├── LinearBVASS.lean           Rank-based bounds
│   ├── Check.lean                 Theorem and axiom checks
│   ├── Examples.lean              Examples
│   ├── Regression.lean            Regression checks
│   ├── AckermannBVASS/            BVASS model and complexity hierarchy
│   ├── BoundedOne/                Machine model and supporting definitions
│   ├── Planar/                    Supporting arithmetic and geometric results
│   ├── …                          Other proof modules
│   ├── VERIFICATION.md            Reserved for manuscript correspondence
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
└── paper/                         Reserved for the manuscript
    └── .gitkeep
```

## Release status

The Lean formalization is available. The manuscript and its correspondence with the Lean development are forthcoming.

## Lean development

[`bvass_reachability_in_F_two_d_minus_one`](lean/ReachabilityTime.lean) states the fixed-dimension upper bound.

## Build and run

With Elan installed, run the following commands from the repository root. The project pins Lean 4.36.0.

```sh
cd lean
lake build
lake env lean --trust=0 Check.lean
lake env leanchecker ReachabilityTime --fresh
```
