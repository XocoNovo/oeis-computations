# Calculs sur les suites OEIS A062714 et A000009

*[English version](README.md)*

Trois résultats obtenus par calcul, chacun avec ses données et les programmes pour le contrôler.

| Dossier | Résultat | Nature de la preuve |
|---|---|---|
| [`permutations-A062714`](permutations-A062714) | Nouvelles bornes supérieures a(13) ≤ 143, a(14) ≤ 167, a(15) ≤ 194 | Suites explicites, contrôlées exactement |
| [`conjecture-A-A000009`](conjecture-A-A000009) | La conjecture de Sun sur les sommes de nombres de partitions strictes est vraie pour tout 1 ≤ n ≤ 4,556·10³⁴⁹ | Preuve Lean 4, axiomes standard |
| | De même pour tout n ≤ 2,038·10⁵⁵⁴ | Calcul contrôlé par deux programmes, sans preuve Lean |
| [`conjecture-B-A000009`](conjecture-B-A000009) | La conjecture de Sun sur q(n) et p(n) n'a aucun contre-exemple pour 8 ≤ n ≤ 4·10⁷ | Calcul, deux tests sur les mêmes résidus |

Ce que ces résultats ne disent pas :

- Les trois valeurs pour [A062714](https://oeis.org/A062714) sont des bornes supérieures. Rien ici ne montre qu'elles sont minimales.
- Les deux conjectures sur [A000009](https://oeis.org/A000009) sont vérifiées sur des intervalles finis. Aucune n'est démontrée.

Publié par XocoNovo. Les programmes, la preuve Lean et ces textes ont été écrits et exécutés avec l'aide de Claude (Anthropic).
Référence à citer (DOI) : [10.5281/zenodo.25880000](https://doi.org/10.5281/zenodo.25880000), qui mène toujours à la dernière version. Version 1.0.0 : [10.5281/zenodo.25880001](https://doi.org/10.5281/zenodo.25880001).

Les explications détaillées de chaque dossier sont en anglais. Licence : [MIT](LICENSE).
