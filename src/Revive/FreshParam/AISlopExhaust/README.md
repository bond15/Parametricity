# Parametricity experiments

[Revive/FreshParam](Revive/FreshParam/) contains the Rocq sources, experiment notes, and proof drivers. [Revive/gen](Revive/gen/) supplies the two shared Autosubst modules. The directory layout preserves the `Revive.FreshParam` and `Revive.gen` imports.

[Revive](Revive/) also contains the PL core, [System F](Revive/SystemF/), and [Plotkin–Abadi](Revive/PlotkinAbadi/) developments. The [working-tree snapshot](worktree/) preserves the edited `Learning`, `Logic`, and `OSum` files and the root configuration from the local `exists` checkout. Its `src/Revive` link points to the shared archive above.

The [existential port log](Revive/FreshParam/EXISTS.md) records progress on primitive existential types. The [realizer report](Revive/FreshParam/ClaudeLiteralF/F-realizers.md) and [decision log](Revive/FreshParam/ClaudeLiteralF/DECISIONS.md) record the nominal experiments.

The [snapshot before primitive existentials](https://github.com/bond15/Parametricity/tree/b28e9c4766db43aa02db32b1d2e6c21f4fe78f78/src/Revive/FreshParam/AISlopExhaust) preserves the original Codex proof against its matching core. To rebuild that proof from that snapshot, run the following command from `AISlopExhaust/`.

```sh
python3 Revive/FreshParam/Codex/Abstraction/Conservativity/check.py --kernel-check
```
