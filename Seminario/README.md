# El kit del seminario

Diez sesiones de 90 minutos (plan en [PLAN_SEMINARIO.md](../PLAN_SEMINARIO.md); la teoría completa en
[docs/GUIA.md](../docs/GUIA.md)). Cada sesión tiene su carpeta:

| Archivo | Qué es |
|---|---|
| `NOTAS.md` | las notas, en español: cada resultado con su intuición, su enunciado, su enunciado en Lean y lo que NO dice; un recuadro «lo que no hay que decir» y preguntas de discusión |
| `Demo.lean` | la demostración en vivo: se abre en el editor y se recorre de arriba abajo |
| `Ejercicios.lean` | ejercicios: cada `sorry` es uno |
| `Soluciones.lean` | sus soluciones, con los mismos enunciados |
| `laboratorio.py` | (sesiones 1, 5 y 7) el laboratorio en Python sobre `scripts/fork.py` |

Las notas y los comentarios de los archivos del seminario están en español. Los de la biblioteca `ToposIA/` están
en inglés; el glosario está en [docs/NOTACION.md](../docs/NOTACION.md).

## Compilar

`Seminario` es una biblioteca de Lean aparte, fuera del objetivo por defecto: los `sorry` de los ejercicios nunca
llegan a `build.sh`.

```sh
lake build Seminario                          # las demostraciones y las soluciones
lake build +Seminario.Sesion01.Ejercicios     # los ejercicios de una sesión (avisa de cada sorry)
python3 Seminario/Sesion01/laboratorio.py     # el laboratorio
```

## Qué garantiza la verificación

`scripts/verify.sh` corre `scripts/check_seminar.py`, que comprueba:

* que las demostraciones y las soluciones compilan sin ninguna advertencia;
* que cada archivo de ejercicios compila con un solo aviso por ejercicio, el de su `sorry`;
* que los ejercicios y las soluciones enuncian los mismos teoremas, con los mismos nombres y en el mismo orden;
* que cada laboratorio coincide con los teoremas de Lean que ilustra (`laboratorio.py --check`);
* que cada nombre citado en las notas existe.

Además, `scripts/check_docs.py` comprueba que cada bloque de Lean de las notas reproduzca la declaración de la
biblioteca o del kit.

## Estado

| Sesión | Tema | Estado |
|---|---|---|
| 1 | ¿Qué sabe cada capa? | completa: notas, demostración, 8 ejercicios con soluciones, laboratorio |
| 2–4 | el sitio, el topos, el funcionamiento | por escribir, después de aprobar el formato de la sesión 1 |
| 5–10 | lo que una capa sabe … lo que no sabemos | esqueleto en [docs/GUIA.md](../docs/GUIA.md) |
