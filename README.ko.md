# Tanzanite

증명 인증서 방출기를 갖춘 CDCL SAT 솔버 (CDCL SAT Solver with Proof Certificate Emitter)

2-Watched-Literals (2WL), VSIDS 브랜칭, 비연대기적 백점핑(non-chronological backjumping) 및 기계적으로 검증 가능한 DRUP/DRAT UNSAT 증명 로그 방출 기능을 갖춘 고성능 갈등 주도 절 학습(Conflict-Driven Clause Learning, CDCL) 불리언 충족 가능성(SAT) 솔버로, Zig로 작성되었습니다.

[English Documentation](README.md)

## 아키텍처

- 갈등 주도 절 학습 (CDCL): 현대적인 1-UIP (First Unique Implication Point) 갈등 그래프 순회를 적용하여 강력한 단언 절(asserting clause)을 도출합니다.
- Two-Watched-Literals (2WL): 절마다 참/거짓이 확정되지 않은 리터럴 2개만을 감시하는 효율적인 불리언 제약 전파(BCP)로 역추적 시 불필요한 절 검사를 배제합니다.
- DRUP 증명 인증서: 충족 불가능(UNSAT) 판정 시 독립적으로 검증 가능한 DRUP (Delete Reverse Unit Propagation) 증명 로그를 기계적으로 생성합니다.
- VSIDS 분기 휴리스틱: Variable State Independent Decaying Sum 알고리즘을 통해 갈등 빈도를 추적하여 활성 탐색 영역의 우선순위를 동적으로 결정합니다.
- 절 아레나 (0.4.0): 모든 절을 32비트 워드 배열 하나에 연속으로 저장하고(헤더, LBD, 활동도, 리터럴) 절 참조는 그 배열의 오프셋입니다. 삭제된 학습 절이 아레나의 절반을 넘으면 압축하고 감시자와 이유 참조를 새 오프셋으로 고칩니다. `gen php 9` 풀이가 Apple Silicon에서 CPU 시간 약 15~17초에서 약 10초로 줄었습니다(부하가 있는 기기 기준, 유휴 상태에서는 약 5초)(같은 탐색, 같은 충돌 수 148,803).

## DIMACS 표준 준수

Tanzanite는 국제 SAT 경진대회의 표준 DIMACS CNF 규격을 준수합니다:

```
c Sample DIMACS CNF
p cnf 3 3
1 2 0
-1 3 0
-2 -3 0
```

## 빌드 및 테스트

```bash
# 단위 테스트 실행
zig build test

# 릴리스 바이너리 및 공유 라이브러리 컴파일
zig build -Doptimize=ReleaseFast
```

## 오류 처리

- 종료 코드: SAT 10, UNSAT 20, UNKNOWN 또는 검증된 증명 0, 거부된 증명 1, 모든 오류 2.
- `--drup`은 입력 식 파일을 덮어쓰지 않으며, `1_2` 같은 숫자 구분자는 오류입니다.
- `auth-check` 명세에는 `states`와 `allow` 상태가 하나 이상 있어야 합니다. `init`의 기본값은 0입니다.

## 0.3.0 변경 사항

- `tanzanite auth-check`: 직접 적은 로그인 상태 기계에서 신원 증명 없이 ALLOW 상태에 이르는 길이 N단계 안에 있는지 확인하고, 있으면 가장 짧은 경로를 출력합니다. 프로그램에서 상태 기계를 추출하지는 않습니다.

## 0.2.0 변경 사항

- 0.1.0의 갈등 분석은 갈등 절의 부정을 학습하여 충족 가능한 식을 UNSAT으로 잘못 판정할 수 있었습니다. 0.2.0은 실제 1-UIP 학습, 재귀적 절 최소화, 힙 기반 VSIDS, 위상 저장, Luby 재시작, LBD 기반 학습 절 삭제(DRUP `d` 줄로 기록)를 구현합니다.
- 내장 DRUP 증명 검사기: `tanzanite check php6.cnf proof.drup` 및 `tanzanite solve php6.cnf --drup proof.drup --verify`. 실패 시 실패 종류와 증명 줄 번호를 보고합니다.
- `solve`와 `check`의 `--json` 출력, `--max-conflicts` 예산(`s UNKNOWN`), `-`를 통한 표준 입력, SAT 경진대회 종료 코드(SAT 10, UNSAT 20).
- `gen` 하위 명령: 비둘기집(`gen php 6`), 무작위 k-SAT(`gen random 100 426 --seed 7`), 패리티 체인(`gen parity 32 --unsat`).
- DIMACS 입력 강화: 줄 번호가 포함된 오류, 헤더 검증, `%` 종료 줄, 변수 수 상한, `--strict` 모드.
- 새 C-ABI 함수: `tanzanite_solve_limited`, `tanzanite_value`, `tanzanite_num_vars`, `tanzanite_set_proof_logging`, `tanzanite_proof`, `tanzanite_version`. 기존 네 함수의 이름과 시그니처는 그대로입니다.

## 라이선스

MIT License - Copyright (c) 2026 Jeong Hoon Kim
