/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.parameter.generic;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.node.parameter.ParameterNode;
import moe.qingu.nickel.command.suggestor.SerialiseSuggestor;
import moe.qingu.nickel.command.claim.Claimer;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QiguaiAAAA
 */
public final class BooleanNode<S,B> extends ParameterNode<Boolean,S,B> {
    private static final String[] POSSIBLE_VALUES = new String[]{"true","false","1","0"};
    public static final DefaultParser<Boolean,Object> DEFAULT_PARSER =
            (node, context) -> Boolean.FALSE;
    public static final Claimer<Object> DEFAULT_CLAIMER = input -> {
        final @Nonnull String token = input.readToken();
        if(input.canRead()) for(final String v: POSSIBLE_VALUES){
            if(v.equals(token)) return ClaimResult.YES;
        }else for(final String v: POSSIBLE_VALUES) if(v.startsWith(token)) return ClaimResult.MAYBE;

        return ClaimResult.NO;
    };

    public static final SerialiseSuggestor<Boolean,Object,Object> DEFAULT_SUGGESTOR = SerialiseSuggestor.ofArray(true,false);

    public BooleanNode(@Nonnull final String name,
                       @Nonnull final OptionalMode optional,
                       @Nullable final ICommandNode<? super S,? super B> child,
                       @Nullable final String localizedName,
                       @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
        setDefaultParser(DEFAULT_PARSER);
        setSuggestProvider(DEFAULT_SUGGESTOR);
    }

    @Nonnull
    @Override
    public Class<Boolean> getTypeClass() {
        return Boolean.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.generic.boolean";
    }

    @Nonnull
    @Override
    public Boolean parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
        return input.readBoolean();
    }

    @Override
    public void scan(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        input.skipContents();
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        return DEFAULT_CLAIMER.judge(input);
    }
}
